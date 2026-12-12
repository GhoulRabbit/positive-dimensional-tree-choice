import DimCharge

/-!
# A certified perfect subtree for every uniformly vanishing capacity

Splitting is allowed after an arbitrary finite delay. The construction
returns a rational table witnessing both membership and all cut bounds.
-/
noncomputable section
namespace SecondPath

def GoesToZero (w : Weight) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ n, ∀ t : Word, n ≤ t.length → w t < r

def Above (s t : Word) : Prop := ∃ u, t = u ++ s

def Splits (S : Tree) (s : Word) : Prop :=
  ∃ t, Above s t ∧ S (false :: t) ∧ S (true :: t)

structure Perfect (S : Tree) : Prop where
  root : S []
  down : Down S
  forks : ∀ s, S s → Splits S s

variable {T S : Tree} {w f : Weight} {s t : Word} {q : ℚ}

theorem Above.self (s : Word) : Above s s := ⟨[], rfl⟩

theorem Above.next (h : Above s t) (b : Bool) : Above s (b :: t) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨b :: u, rfl⟩

def Pos (f : Weight) : Tree := fun t => 0 < f t

theorem Feasible.down (hf : Feasible T w f) : Down (Pos f) := by
  intro b s h
  unfold Pos at *
  rw [hf.split s]
  cases b
  · exact add_pos_of_pos_of_nonneg h (hf.nn _)
  · exact add_pos_of_nonneg_of_pos (hf.nn _) h

theorem Feasible.copy (hf : Feasible T w f) (h : ¬Splits (Pos f) s)
    (n : ℕ) : ∃ t, Above s t ∧ n ≤ t.length ∧ f t = f s := by
  induction n with
  | zero => exact ⟨s, Above.self s, Nat.zero_le _, rfl⟩
  | succ n ih =>
    obtain ⟨t, hu, hl, he⟩ := ih
    have hsum := hf.split t
    by_cases hp : 0 < f (false :: t)
    · have h0 : f (true :: t) = 0 := le_antisymm
        (le_of_not_gt fun h' => h ⟨t, hu, hp, h'⟩) (hf.nn _)
      exact ⟨false :: t, hu.next _, Nat.succ_le_succ hl, by linarith⟩
    · have h0 : f (false :: t) = 0 := le_antisymm (le_of_not_gt hp) (hf.nn _)
      exact ⟨true :: t, hu.next _, Nat.succ_le_succ hl, by linarith⟩

theorem Feasible.forks (hf : Feasible T w f) (hv : GoesToZero w) (hs : Pos f s) :
    Splits (Pos f) s := by
  obtain ⟨n, hn⟩ := hv (f s) hs
  by_contra h
  obtain ⟨t, _, hl, he⟩ := hf.copy h n
  exact (not_lt_of_ge (hf.cap t)) (he.symm ▸ hn t hl)

theorem Feasible.perfect (hf : Feasible T w f) (hv : GoesToZero w) (hp : 0 < f []) :
    Perfect (Pos f) :=
  ⟨hp, hf.down, fun _ hs => hf.forks hv hs⟩

theorem pos_thin (f : Weight) (a : ℚ) : Pos (thin f a) = support f a := by
  funext t
  exact propext Rat.cast_pos

theorem support_perfect (hf : Feasible T w f) (hv : GoesToZero w) (hq : 0 < q)
    (hl : (q:ℝ) < f []) : Perfect (support f q) := by
  have ht := thin_feasible hf (q := q) ⟨hq.le, fun _ => hl⟩
  rw [← pos_thin]
  exact ht.perfect hv (Rat.cast_pos.mpr hq)

/-- A single table answers membership queries and certifies all cuts.
Only a strict loss of root mass is required, with no change in weight. -/
theorem extract (hw : ∀ t, 0 ≤ w t) (hv : GoesToZero w) {c : ℝ}
    (hc : Bound T w [] c) (hq : 0 < q) (hl : (q:ℝ) < c) :
    ∃ (U : Tree) (d : Word → ℚ), Perfect U ∧ (∀ s, U s → T s) ∧
      (∀ s, U s ↔ 0 < d s) ∧ d [] = q ∧
      Feasible U w (fun s => (d s : ℝ)) ∧ Bound U w [] q := by
  obtain ⟨g, hg, rfl⟩ :=
    (cut_flow hw ((Rat.cast_pos.mpr hq).trans hl).le).mp hc
  have h : Fits q (g []) := ⟨hq.le, fun _ => hl⟩
  exact ⟨support g q, charge g q, support_perfect hg hv hq hl,
    keep hg h, fun _ => Iff.rfl, rfl, thin_feasible hg h, retained_bound hg h⟩
end SecondPath

#print axioms SecondPath.Above.self
#print axioms SecondPath.Above.next
#print axioms SecondPath.Feasible.down
#print axioms SecondPath.Feasible.copy
#print axioms SecondPath.Feasible.forks
#print axioms SecondPath.Feasible.perfect
#print axioms SecondPath.pos_thin
#print axioms SecondPath.support_perfect
#print axioms SecondPath.extract
