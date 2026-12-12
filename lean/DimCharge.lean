import DimCut

/-!
# Strict rational charges

The split test never asks whether a real is zero. For rational
entries, it needs just the zero test on the entry and strict
comparison with a child mass when the entry is positive.
-/
noncomputable section
namespace SecondPath

structure Fits (q : ℚ) (x : ℝ) : Prop where
  nn : 0 ≤ q
  slack : 0 < q → (q : ℝ) < x

variable {T : Tree} {f w : Weight} {x y : ℝ} {q r : ℚ}

theorem Fits.le (h : Fits q x) (hx : 0 ≤ x) : (q : ℝ) ≤ x := by
  rcases h.nn.eq_or_lt with hq | hq
  · simpa [← hq] using hx
  · exact (h.slack hq).le

theorem Fits.shrink (h : Fits q x) (hr : 0 ≤ r) (hle : r ≤ q) : Fits r x :=
  ⟨hr, fun hp => lt_of_le_of_lt (Rat.cast_le.mpr hle) (h.slack (hp.trans_le hle))⟩

theorem below (hx : 0 ≤ x) {e : ℝ} (he : 0 < e) :
    ∃ r : ℚ, Fits r x ∧ x - e < (r : ℝ) := by
  rcases hx.eq_or_lt with h | h
  · refine ⟨0, ⟨le_rfl, fun p => (lt_irrefl _ p).elim⟩, ?_⟩
    rw [Rat.cast_zero, ← h]
    linarith
  · obtain ⟨r, hr, hxr⟩ := exists_rat_btwn (max_lt h (sub_lt_self x he))
    obtain ⟨hp, hl⟩ := max_lt_iff.mp hr
    exact ⟨r, ⟨(Rat.cast_pos.mp hp).le, fun _ => hxr⟩, hl⟩

def Valid (x y : ℝ) (q u : ℚ) : Prop := Fits u x ∧ Fits (q-u) y

theorem cuts_exist (hx : 0 ≤ x) (hy : 0 ≤ y) (h : Fits q (x+y)) :
    ∃ u, Valid x y q u := by
  rcases h.nn.eq_or_lt with hq | hq
  · subst q
    exact ⟨0, ⟨le_rfl, fun p => (lt_irrefl _ p).elim⟩, by
      rw [sub_zero]
      exact ⟨le_rfl, fun p => (lt_irrefl _ p).elim⟩⟩
  · have d := h.slack hq
    have he : 0 < (x+y-(q:ℝ))/2 := by linarith
    obtain ⟨a, ha, la⟩ := below hx he
    obtain ⟨b, hb, lb⟩ := below hy he
    have sum : q < a + b := by
      apply (Rat.cast_lt (K := ℝ)).mp
      rw [Rat.cast_add]
      linarith
    refine ⟨min q a, ha.shrink (le_min h.nn ha.nn) (min_le_right _ _), ?_⟩
    apply hb.shrink (sub_nonneg.mpr (min_le_left _ _))
    rcases le_total q a with k | k
    · simpa [min_eq_left k] using hb.nn
    · rw [min_eq_right k]
      linarith

/- Totalize the local search away from the feasible part of its domain. -/
open Classical in
def left (x y : ℝ) (q : ℚ) :=
  if h : ∃ u, Valid x y q u then h.choose else 0

theorem left_valid (hx : 0 ≤ x) (hy : 0 ≤ y) (h : Fits q (x+y)) :
    Valid x y q (left x y q) := by
  have h' := cuts_exist hx hy h
  rw [left, dif_pos h']
  exact h'.choose_spec

def charge (f : Weight) (a : ℚ) : Word → ℚ
  | [] => a
  | false :: t => left (f (false :: t)) (f (true :: t)) (charge f a t)
  | true :: t => charge f a t - left (f (false :: t)) (f (true :: t)) (charge f a t)

theorem charge_fits (hf : Feasible T w f) (h : Fits q (f [])) (t : Word) :
    Fits (charge f q t) (f t) := by
  induction t with
  | nil => exact h
  | cons d t ih =>
    rw [hf.split t] at ih
    have hl := left_valid (hf.nn _) (hf.nn _) ih
    cases d
    · exact hl.1
    · exact hl.2

def support (f : Weight) (a : ℚ) : Tree := fun t => 0 < charge f a t

theorem charge_split (f : Weight) (a : ℚ) (t : Word) :
    charge f a t = charge f a (false :: t) + charge f a (true :: t) := by
  simp only [charge]
  linarith

theorem keep (hf : Feasible T w f) (h : Fits q (f [])) (t : Word) :
    support f q t → T t := by
  intro ht
  by_contra hno
  have hi := (charge_fits hf h t).slack ht
  rw [hf.outside _ hno] at hi
  exact (not_lt_of_ge ((Rat.cast_pos.mpr ht).le)) hi

def thin (f : Weight) (q : ℚ) : Weight := fun t => ↑(charge f q t)

theorem thin_feasible (hf : Feasible T w f) (h : Fits q (f [])) :
    Feasible (support f q) w (thin f q) := by
  have lim := charge_fits hf h
  refine ⟨fun t => Rat.cast_nonneg.mpr (lim t).nn,
    fun t => ((lim t).le (hf.nn t)).trans (hf.cap t), ?_, ?_⟩
  · intro s hs
    have z := le_antisymm (le_of_not_gt hs) (lim s).nn
    simp [thin, z]
  · intro t
    simp only [thin, ← Rat.cast_add, ← charge_split]

theorem retained_bound (hf : Feasible T w f) (h : Fits q (f [])) :
    Bound (support f q) w [] q := (thin_feasible hf h).pay []
end SecondPath

#print axioms SecondPath.Fits.le
#print axioms SecondPath.Fits.shrink
#print axioms SecondPath.below
#print axioms SecondPath.cuts_exist
#print axioms SecondPath.left_valid
#print axioms SecondPath.charge_fits
#print axioms SecondPath.charge_split
#print axioms SecondPath.keep
#print axioms SecondPath.thin_feasible
#print axioms SecondPath.retained_bound
