import DimSystem

/-!
# Saturated copies and the exclusion of a lone branch

The first lemma applies even at a vertex which only splits much later.
The exclusion criterion works directly for perfect subtrees, including
ones with zero-content branches.
-/
namespace SecondPath
variable {S : Tree} {s : Word}

theorem Down.suffix (h : Down S) {t : Word} (e : Above s t) (ht : S t) : S s := by
  obtain ⟨u,rfl⟩ := e
  induction u with
  | nil => exact ht
  | cons b u ih => exact ih (h b _ ht)

theorem Perfect.child (h : Perfect S) (g : S s) : ∃ a, S (a :: s) := by
  obtain ⟨t, ⟨u,rfl⟩, hu,_⟩ := h.forks s g
  induction u using List.reverseRecOn with
  | nil => exact ⟨false, hu⟩
  | append_singleton u a _ =>
    refine ⟨a, h.down.suffix (t := false :: (u ++ [a]) ++ s) ?_ hu⟩
    exact ⟨false :: u, by simp⟩

namespace Machine
variable {M : Machine} {q : State}

theorem solid (hq : M.permitted q) (ha : ∀ b, M.advance q false b = q)
    (h : M.At s q) : V M.tree s = half s := by
  refine le_antisymm (V_cap _ _) (le_value ?_)
  have g : ∀ t x, Cut M.tree half t x →
      (M.At t q ∨ ∃ u : Word, t = false :: u ∧ M.At u q) → half t ≤ x := by
    intro t x hc
    induction hc with
    | stop => exact fun _ => le_rfl
    | empty u miss =>
      rintro (k|⟨u,rfl,k⟩)
      · exact (miss (k.mem.mpr hq)).elim
      · have e : M.run u = (q, none) := k
        exact (miss (by simpa [tree,run,e,tick] using hq)).elim
    | @join t u v l r ihl ihr =>
      rintro (k|⟨a,rfl,k⟩)
      · have le := ihl (Or.inr ⟨_, rfl, k⟩)
        rw [half_mark k.even] at le
        exact le.trans (le_add_of_nonneg_right (r.nn half_nn))
      · have p (b) : M.At (pair a false b) q := by
          have e := k.next false b
          rw [ha] at e
          exact e
        have le := add_le_add (ihl (Or.inl (p false))) (ihr (Or.inl (p true)))
        change half (pair a false false) + half (pair a false true) ≤ u+v at le
        rw [half_pair,half_pair,add_halves] at le
        rwa [half_mark k.even]
  exact fun x hc => g s x hc (.inl h)

theorem At.full (h : M.At s .full) : V M.tree s = half s :=
  solid (q := .full) trivial (fun _ => rfl) h

theorem At.test {i j : ℕ} (h : M.At s (.test i j))
    (ok : ∀ t, M.entry i j t = true) : V M.tree s = half s :=
  solid (q := .test i j) ok (fun _ => rfl) h

/-- If a collection of states is closed on the sole surviving block
00, no perfect subtree can reach it. -/
theorem alone (P : State → Prop)
    (hP : ∀ z, P z → ∀ a b, M.permitted (M.advance z a b) →
      a = false ∧ b = false ∧ P (M.advance z a b))
    (k : P q) (h : M.At s q) (inc : Below S M.tree) (ps : Perfect S) : ¬ S s := by
  let R : Word → Prop := fun t => P (M.run t).1 ∧ (M.run t).2 ≠ some true
  have root : R s := by
    unfold R
    rw [show M.run s = (q,none) from h]
    exact ⟨k, by simp⟩
  have go (t : Word) (b : Bool) (r : R t) (ht : S (b :: t)) :
      b = false ∧ R (b :: t) := by
    unfold R at r ⊢
    rw [run]
    obtain ⟨⟨z,f⟩,e⟩ : ∃ x, M.run t = x := ⟨_,rfl⟩
    rw [e] at r ⊢
    cases f with
    | none =>
      obtain ⟨d,hd⟩ := ps.child ht
      have g := inc _ hd
      change M.permitted (M.run (d :: b :: t)).1 at g
      rw [run,run,e] at g
      have k0 := (hP z r.1 b d g).1
      exact ⟨k0, r.1, by simp [tick,k0]⟩
    | some a =>
      have g := inc _ ht
      change M.permitted (M.run (b :: t)).1 at g
      rw [run,e] at g
      have p := hP z r.1 a b g
      exact ⟨p.2.1,p.2.2,by simp [tick]⟩
  intro hs
  obtain ⟨t, ⟨u, rfl⟩, _, ht⟩ := ps.forks s hs
  have inheritR : ∀ l : Word, S (l ++ s) → R (l ++ s) := by
    intro l g
    induction l with
    | nil => exact root
    | cons a l ih => exact (go _ a (ih (ps.down _ _ g)) g).2
  exact Bool.false_ne_true (go _ true (inheritR _ (ps.down _ _ ht)) ht).1.symm
end Machine
end SecondPath

#print axioms SecondPath.Down.suffix
#print axioms SecondPath.Perfect.child
#print axioms SecondPath.Machine.solid
#print axioms SecondPath.Machine.At.full
#print axioms SecondPath.Machine.At.test
#print axioms SecondPath.Machine.alone
