import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith

/-!
# Finite cuts and arbitrary capacities on a binary tree

Words are stored newest bit first. A derivation of `Cut` is a finite
stopping rule. Stop at a node and pay its weight, drop an absent
subtree, or pay for both child subtrees. No height bound is fixed.
-/
noncomputable section
namespace SecondPath
abbrev Word := List Bool
abbrev Tree := Word → Prop
abbrev Weight := Word → ℝ

def Down (T : Tree) : Prop := ∀ b s, T (b :: s) → T s

inductive Cut (T : Tree) (w : Weight) : Word → ℝ → Prop where
  | stop (s) : Cut T w s (w s)
  | empty (s) (miss : ¬T s) : Cut T w s 0
  | join {s u v} (l : Cut T w (false :: s) u)
      (r : Cut T w (true :: s) v) : Cut T w s (u+v)

def Bound (T : Tree) (w : Weight) (s : Word) (m : ℝ) : Prop :=
  ∀ x, Cut T w s x → m ≤ x

def value (T : Tree) (w : Weight) (s : Word) :=
  sInf {x | Cut T w s x}

structure Feasible (T : Tree) (w f : Weight) : Prop where
  nn : ∀ s, 0 ≤ f s
  cap : ∀ s, f s ≤ w s
  outside : ∀ s, ¬T s → f s = 0
  split : ∀ s, f s = f (false :: s) + f (true :: s)

variable {T : Tree} {w f : Weight} {s : Word} {x a b : ℝ}

theorem Cut.nn (h : Cut T w s x) (hw : ∀ t, 0 ≤ w t) : 0 ≤ x := by
  induction h with
  | stop t => exact hw t
  | empty => exact le_rfl
  | join _ _ l r => exact add_nonneg l r

theorem Feasible.pay (hf : Feasible T w f) (t : Word) : Bound T w t (f t) := by
  intro x h
  induction h with
  | stop s => exact hf.cap s
  | empty s k => exact (hf.outside s k).le
  | @join s u v _ _ l r => exact (hf.split s).le.trans (add_le_add l r)

theorem le_value (h : Bound T w s a) : a ≤ value T w s :=
  le_csInf ⟨w s, Cut.stop _⟩ (fun _ hx => h _ hx)

theorem value_le (hw : ∀ t, 0 ≤ w t) (h : Cut T w s x) : value T w s ≤ x :=
  csInf_le (show BddBelow {y | Cut T w s y} from
    ⟨0, fun _ hy => Cut.nn hy hw⟩) h

theorem value_nn (hw : ∀ t, 0 ≤ w t) (t : Word) : 0 ≤ value T w t :=
  le_value (fun _ h => h.nn hw)

theorem value_empty (hw : ∀ t, 0 ≤ w t) (h : ¬T s) : value T w s = 0 :=
  le_antisymm (value_le hw (.empty _ h)) (value_nn hw _)

/-- Two applications of the lower-bound property suffice. There need
not be a minimizing finite cut in either subtree. -/
theorem value_split_le (hw : ∀ t, 0 ≤ w t) (t : Word) :
    value T w t ≤ value T w (false :: t) + value T w (true :: t) := by
  apply sub_le_iff_le_add.mp
  apply le_value
  intro u hu
  apply sub_le_iff_le_add.mpr
  apply sub_le_iff_le_add'.mp
  apply le_value
  intro v hv
  exact sub_le_iff_le_add'.mpr (value_le hw (.join hu hv))

theorem value_eq (hw : ∀ t, 0 ≤ w t) (h : T s) :
    value T w s = min (w s) (value T w (false :: s) + value T w (true :: s)) := by
  refine le_antisymm (le_min (value_le hw (.stop _)) (value_split_le hw s)) ?_
  apply le_value
  intro x hx
  cases hx with
  | stop => exact min_le_left _ _
  | empty t k => exact (k h).elim
  | join l r => exact (min_le_right _ _).trans (add_le_add (value_le hw l) (value_le hw r))

/-- Send as much as possible to the left child. -/
def fill (T : Tree) (w : Weight) (c : ℝ) : Weight
  | [] => c
  | false :: t => min (fill T w c t) (value T w (false :: t))
  | true :: t => fill T w c t - min (fill T w c t) (value T w (false :: t))

theorem fill_limits (hw : ∀ t, 0 ≤ w t) (ha : 0 ≤ a) (hb : Bound T w [] a) (t : Word) :
    0 ≤ fill T w a t ∧ fill T w a t ≤ value T w t := by
  induction t with
  | nil => exact ⟨ha, le_value hb⟩
  | cons d t ih =>
    cases d
    · exact ⟨le_min ih.1 (value_nn hw _), min_le_right _ _⟩
    · rw [fill]
      refine ⟨sub_nonneg.mpr (min_le_left _ _), sub_le_iff_le_add.mpr ?_⟩
      rw [add_min]
      exact le_min (le_add_of_nonneg_left (value_nn hw _))
        ((ih.2.trans (value_split_le hw _)).trans (add_comm _ _).le)

theorem fill_feasible (hw : ∀ t, 0 ≤ w t) (ha : 0 ≤ a) (hb : Bound T w [] a) :
    Feasible T w (fill T w a) := by
  have h := fill_limits hw ha hb
  refine ⟨fun s => (h s).1, fun s => (h s).2.trans (value_le hw (.stop _)), ?_, ?_⟩
  · exact fun t ht => le_antisymm ((h t).2.trans (value_empty hw ht).le) (h t).1
  · intro t
    simp only [fill]
    linarith

theorem cut_flow (hw : ∀ t, 0 ≤ w t) (ha : 0 ≤ a) :
    Bound T w [] a ↔ ∃ g, Feasible T w g ∧ g [] = a := by
  refine ⟨fun h => ⟨fill T w a, fill_feasible hw ha h, rfl⟩, ?_⟩
  rintro ⟨g, hg, rfl⟩
  exact hg.pay []
end SecondPath

#print axioms SecondPath.Cut.nn
#print axioms SecondPath.Feasible.pay
#print axioms SecondPath.le_value
#print axioms SecondPath.value_le
#print axioms SecondPath.value_nn
#print axioms SecondPath.value_empty
#print axioms SecondPath.value_split_le
#print axioms SecondPath.value_eq
#print axioms SecondPath.fill_limits
#print axioms SecondPath.fill_feasible
#print axioms SecondPath.cut_flow
