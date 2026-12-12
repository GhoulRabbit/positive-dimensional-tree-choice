import DimCube

/-!
# Local fullness implies perfectness of the actual prefix tree

For the half-dimensional capacity, the cost in a relative cylinder
at its root bounds the cost at the empty sequence. This avoids
choosing a point from an unspecified perfect kernel.
-/
namespace SecondPath
variable {C : Body} {x : Bits} {n : ℕ}

theorem raise_cost {S : Tree} {u v : Weight} (h : ∀ t, u t ≤ v t)
    {t : Word} {r : ℝ} (a : Cut S v t r) : ∃ m, m ≤ r ∧ Cut S u t m := by
  induction a with
  | stop s => exact ⟨_,h s,.stop _⟩
  | empty s miss => exact ⟨0,le_rfl,.empty s miss⟩
  | join _ _ hl hr =>
    obtain ⟨_,l,p⟩ := hl
    obtain ⟨_,g,q⟩ := hr
    exact ⟨_,add_le_add l g,.join p q⟩

theorem FullDim.half_pos (h : FullDim C) : 0 < V (stem C) [] := by
  obtain ⟨k,hk⟩ := h 2 le_rfl
  apply lt_of_lt_of_le (dyad_pos k)
  apply le_value
  intro r cut
  have le (s : Word) : exponent 2 s ≤ half s := by
    have e : half s = dyad (s.length/2) := by simp [half,dyad,one_div_pow]
    rw [e]
    apply dyad_anti
    omega
  obtain ⟨m,hm,g⟩ := raise_cost le cut
  exact (hk m g).trans hm

theorem local_prefix (C : Body) (x : Bits) (m n : ℕ) (g : m < n)
    (b : Bool) (h : stem (Near C x n) (b :: seg x m)) : b = x m := by
  obtain ⟨y,hy,e⟩ := h
  rw [List.length_cons,seg_len,seg,List.cons.injEq] at e
  exact (hy.2 m g |>.trans e.1).symm

theorem local_cost (C : Body) (x : Bits) (m n : ℕ) (h : m ≤ n) :
    V (stem (Near C x n)) [] ≤ V (stem (Near C x n)) (seg x m) := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    have le := (ih (by omega)).trans (value_split_le half_nn _)
    rw [seg]
    cases e : x m with
    | false =>
      have k : ¬ stem (Near C x n) (true :: seg x m) := fun p =>
        Bool.false_ne_true (e.symm.trans (local_prefix C x m n h _ p).symm)
      rw [value_empty half_nn k,add_zero] at le
      exact le
    | true =>
      have k : ¬ stem (Near C x n) (false :: seg x m) := fun p =>
        Bool.false_ne_true ((local_prefix C x m n h _ p).trans e)
      rw [value_empty half_nn k,zero_add] at le
      exact le

theorem local_live (h : LocalFull C) : Below (stem C) (live (stem C) half) := by
  rintro s ⟨y,hy,e⟩
  have inc : Below (stem (Near C y s.length)) (stem C) := by
    rintro _ ⟨z,hz,k⟩
    exact ⟨z,hz.1,k⟩
  have g := ((h y hy s.length).half_pos).trans_le (local_cost C y _ _ le_rfl)
  rw [e] at g
  exact g.trans_le (value_mono half_nn inc _)

theorem local_perfect (h : LocalFull C) (hx : C x) : Perfect (stem C) := by
  have p : stem C [] := ⟨x,hx,rfl⟩
  refine ⟨p,stem_down C,?_⟩
  intro s hs
  obtain ⟨t,u,l,r⟩ := live_forks half_nn half_vanish (local_live h s hs)
  exact ⟨t,u,live_sub half_nn _ l,live_sub half_nn _ r⟩
end SecondPath

#print axioms SecondPath.raise_cost
#print axioms SecondPath.FullDim.half_pos
#print axioms SecondPath.local_prefix
#print axioms SecondPath.local_cost
#print axioms SecondPath.local_live
#print axioms SecondPath.local_perfect
