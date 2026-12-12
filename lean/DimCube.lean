import DimSparse

/-!
# Local dimension from the free digits of a subcube

A cut below a compatible word must pay at least that word's free-bit
charge. The proof applies to any closed set containing the subcube.
-/
namespace SecondPath

def extend (x : Bits) (n : ℕ) (b : Bool) : Bits := fun i => if i = n then b else x i
variable {C : Body} {M : ℕ → Prop} {x y : Bits} {s : Word}

theorem seg_extend (y : Bits) (b : Bool) (h : seg y s.length = s) :
    seg (extend y s.length b) (b :: s).length = b :: s := by
  have k : Same (extend y s.length b) y s.length :=
    fun i hi => if_neg hi.ne
  rw [List.length_cons,seg,same_seg.mp k,h]
  simp [extend]

theorem cube_fork (h : stem (Cube M x) s) (free : ¬M s.length) (b : Bool) :
    stem (Cube M x) (b :: s) := by
  obtain ⟨y,hy,e⟩ := h
  refine ⟨extend y s.length b,?_,seg_extend _ _ e⟩
  intro i hi
  have ne : i ≠ s.length := fun k => free (k ▸ hi)
  simpa [extend,ne] using hy i hi

theorem subcube_bound (b o d : ℕ) (hd : 0 < d) (x : Bits)
    (g : ∀ y, Cube (sparse b o) x y → C y)
    {s : Word} {r : ℝ} (cut : Cut (stem C) (exponent d) s r)
    (h : stem (Cube (sparse b o) x) s) :
    dyad (b+d+1 + freedom (sparse b o) s.length) ≤ r := by
  induction cut with
  | stop t =>
    apply dyad_anti
    have k := sparse_bound b o d t.length hd
    unfold freedom
    omega
  | empty t miss =>
    obtain ⟨y,hy,e⟩ := h
    exact False.elim (miss ⟨y,g y hy,e⟩)
  | @join t u v l r hl hr =>
    by_cases e : sparse b o t.length
    · obtain ⟨y,hy,k⟩ := h
      have f : stem (Cube (sparse b o) x) (y t.length :: t) :=
        ⟨y,hy,by rw [List.length_cons,seg,k]⟩
      have nn (t) : 0 ≤ exponent d t := (dyad_pos _).le
      cases hbit : y t.length with
      | false =>
        rw [hbit] at f
        have g0 := hl f
        rw [List.length_cons, free_pin e] at g0
        exact g0.trans (le_add_of_nonneg_right (r.nn nn))
      | true =>
        rw [hbit] at f
        have g1 := hr f
        rw [List.length_cons, free_pin e] at g1
        exact g1.trans (le_add_of_nonneg_left (l.nn nn))
    · have m := add_le_add (hl (cube_fork h e false)) (hr (cube_fork h e true))
      simp only [List.length_cons,free_step e,← Nat.add_assoc,dyad_step,add_halves] at m
      exact m

theorem subcube_full (b o : ℕ) (x : Bits)
    (g : ∀ y, Cube (sparse b o) x y → C y) : FullDim C := by
  intro d hd
  refine ⟨b+d+1, fun r cut => ?_⟩
  have u : stem (Cube (sparse b o) x) [] := ⟨x,fun _ _ => rfl,rfl⟩
  simpa [freedom] using subcube_bound b o d (by omega) x g cut u

theorem full_mono {A B : Body} (g : ∀ x, A x → B x) (h : FullDim A) : FullDim B := by
  intro d hd
  obtain ⟨k,hk⟩ := h d hd
  exact ⟨k,hk.mono (fun _ m => by obtain ⟨x,hx,e⟩ := m; exact ⟨x,g _ hx,e⟩)⟩

theorem subcube_local {n : ℕ} {y : Bits} (b o : ℕ) (x : Bits)
    (g : ∀ z, Cube (sparse b o) x z → C z) (a : Same y x n) :
    FullDim (Near C y n) := by
  apply subcube_full (b+n) o x
  intro z hz
  refine ⟨g z ?_, a.trans ?_⟩
  · rintro i (p|p)
    · exact hz i (.inl (by omega))
    · exact hz i (.inr p)
  · exact fun i hi => (hz i (.inl (by omega))).symm
end SecondPath

#print axioms SecondPath.seg_extend
#print axioms SecondPath.cube_fork
#print axioms SecondPath.subcube_bound
#print axioms SecondPath.subcube_full
#print axioms SecondPath.full_mono
#print axioms SecondPath.subcube_local
