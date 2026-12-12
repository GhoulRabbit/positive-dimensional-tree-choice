import DimPerfect

/-!
# Closed cut constraints, local positivity and full content

Monotone convergence is used only for decreasing predicates on words.
The resulting argument does not need a modulus or a choice of measures.
-/
noncomputable section
namespace SecondPath
def Below (A B : Tree) : Prop := ∀ s, A s → B s

variable {T S : Tree} {w f : Weight} {x c : ℝ} {s : Word}
theorem Cut.weaken (h : Cut T w s x) (inc : Below S T) : Cut S w s x := by
  induction h with
  | stop => exact .stop _
  | empty _ miss => exact .empty _ (fun k => miss (inc _ k))
  | join _ _ l r => exact .join l r

theorem Bound.mono (h : Bound S w s c) (inc : Below S T) : Bound T w s c :=
  fun _ k => h _ (k.weaken inc)

theorem value_mono (hw : ∀ t, 0 ≤ w t) (inc : Below S T) (s : Word) :
    value S w s ≤ value T w s :=
  le_value (fun _ h => value_le hw (h.weaken inc))

def Inter (F : ℕ → Tree) : Tree := fun s => ∀ n, F n s

theorem Cut.finite (F : ℕ → Tree) (dec : ∀ i j, i ≤ j → Below (F j) (F i))
    (h : Cut (Inter F) w s x) : ∃ i, Cut (F i) w s x := by
  induction h with
  | stop => exact ⟨0, .stop _⟩
  | empty t miss =>
    obtain ⟨i, hi⟩ := not_forall.mp miss
    exact ⟨i, .empty _ hi⟩
  | join _ _ l r =>
    obtain ⟨i, hi⟩ := l
    obtain ⟨j, hj⟩ := r
    exact ⟨max i j, .join (hi.weaken (dec _ _ (le_max_left _ _)))
      (hj.weaken (dec _ _ (le_max_right _ _)))⟩

theorem closed_bound (F : ℕ → Tree) (dec : ∀ i j, i ≤ j → Below (F j) (F i))
    (h : ∀ i, Bound (F i) w s c) : Bound (Inter F) w s c := by
  intro x g
  obtain ⟨i, hi⟩ := g.finite F dec
  exact h i _ hi

theorem Feasible.positive (hf : Feasible T w f) : Below (Pos f) T := by
  intro t ht
  by_contra hn
  exact (lt_irrefl (0 : ℝ)) (show (0 : ℝ) < 0 from
    (show 0 < f t from ht).trans_le (hf.outside t hn).le)

theorem Feasible.restrict (hf : Feasible T w f) (h : Below (Pos f) S) :
    Feasible S w f := by
  refine ⟨hf.nn, hf.cap, ?_, hf.split⟩
  intro t hn
  exact le_antisymm (le_of_not_gt fun hp => hn (h _ hp)) (hf.nn t)

def live (T : Tree) (w : Weight) : Tree := fun t => 0 < value T w t

theorem live_sub (hw : ∀ t, 0 ≤ w t) : Below (live T w) T := by
  intro t k
  by_contra hn
  exact (lt_irrefl (0 : ℝ)) ((show 0 < value T w t from k).trans_le (value_empty hw hn).le)

theorem live_down (hw : ∀ t, 0 < w t) (hd : Down T) : Down (live T w) := by
  intro b t h
  have hn := fun s => (hw s).le
  unfold live
  rw [value_eq hn (hd _ _ (live_sub hn _ h))]
  apply lt_min (hw _)
  cases b
  · exact add_pos_of_pos_of_nonneg h (value_nn hn _)
  · exact add_pos_of_nonneg_of_pos (value_nn hn _) h

theorem live_bound (hw : ∀ t, 0 ≤ w t) :
    Bound (live T w) w [] (value T w []) := by
  have h : Bound T w [] (value T w []) := fun _ k => value_le hw k
  obtain ⟨g, hg, e⟩ := (cut_flow hw (value_nn hw _)).mp h
  have incl : Below (Pos g) (live T w) := fun t p =>
    lt_of_lt_of_le p (le_value (hg.pay t))
  rw [← e]
  exact (hg.restrict incl).pay _

theorem live_value (hw : ∀ t, 0 ≤ w t) :
    value (live T w) w [] = value T w [] :=
  le_antisymm (value_mono hw (live_sub hw) _) (le_value (live_bound hw))

/-- Pointwise positivity can be read with two alternating number tests:
one strictly positive rational threshold and all finite cuts. -/
theorem live_iff (hw : ∀ t, 0 ≤ w t) :
    live T w s ↔ ∃ r : ℚ, 0 < r ∧ Bound T w s r := by
  constructor
  · intro h
    obtain ⟨r, hr, hl⟩ := exists_rat_btwn (show 0 < value T w s from h)
    exact ⟨r, Rat.cast_pos.mp hr, fun _ k => hl.le.trans (value_le hw k)⟩
  · rintro ⟨r,h,g⟩
    exact lt_of_lt_of_le (Rat.cast_pos.mpr h) (le_value g)

theorem live_forks (hw : ∀ t, 0 ≤ w t) (hv : GoesToZero w) (hs : live T w s) :
    Splits (live T w) s := by
  by_contra h
  have chase : ∀ n : ℕ, ∃ t, Above s t ∧ n ≤ t.length ∧ value T w s ≤ value T w t := by
    intro n
    induction n with
    | zero => exact ⟨s, Above.self _, Nat.zero_le _, le_rfl⟩
    | succ n ih =>
      obtain ⟨t, ht, hn, he⟩ := ih
      have add := he.trans (value_split_le hw t)
      by_cases k : live T w (false :: t)
      · have z : value T w (true :: t) ≤ 0 := le_of_not_gt (fun p => h ⟨t, ht, k, p⟩)
        exact ⟨false :: t, ht.next _, Nat.succ_le_succ hn, by linarith⟩
      · have z : value T w (false :: t) ≤ 0 := le_of_not_gt k
        exact ⟨true :: t, ht.next _, Nat.succ_le_succ hn, by linarith⟩
  obtain ⟨n, hn⟩ := hv (value T w s) hs
  obtain ⟨t, _, hlen, le⟩ := chase n
  exact (not_lt_of_ge (le.trans (value_le hw (.stop t)))) (hn _ hlen)

theorem maximum (hw : ∀ t, 0 < w t) (hv : GoesToZero w) (hd : Down T)
    (h : 0 < value T w []) :
    Perfect (live T w) ∧ Below (live T w) T ∧ value (live T w) w [] = value T w [] := by
  have hn := fun s => (hw s).le
  exact ⟨⟨h, live_down hw hd, fun _ => live_forks hn hv⟩, live_sub hn, live_value hn⟩
end SecondPath

#print axioms SecondPath.Cut.weaken
#print axioms SecondPath.Bound.mono
#print axioms SecondPath.value_mono
#print axioms SecondPath.Cut.finite
#print axioms SecondPath.closed_bound
#print axioms SecondPath.Feasible.positive
#print axioms SecondPath.Feasible.restrict
#print axioms SecondPath.live_sub
#print axioms SecondPath.live_down
#print axioms SecondPath.live_bound
#print axioms SecondPath.live_value
#print axioms SecondPath.live_iff
#print axioms SecondPath.live_forks
#print axioms SecondPath.maximum
