import DimOrder
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The dyadic half-dimensional capacity

A block consists of a marker followed by a data bit. At an even
level the marker is free of cost. Reading the data bit halves the
capacity. All estimates here are for the actual binary-tree cuts.
-/
noncomputable section
namespace SecondPath

def half (s : Word) : ℝ := ((2:ℝ)^(s.length/2))⁻¹
def pair (s : Word) (a b : Bool) : Word := b :: a :: s
def even (s : Word) : Prop := s.length % 2 = 0

theorem even_pair {s : Word} (he : even s) (a b : Bool) : even (pair s a b) := by
  unfold even at *
  simp only [pair, List.length_cons]
  omega

theorem half_pos (s : Word) : 0 < half s := by unfold half; positivity
theorem half_nn (s : Word) : 0 ≤ half s := (half_pos _).le
@[simp] theorem half_root : half [] = 1 := by simp [half]
theorem half_mark {s : Word} (h : even s) (a : Bool) : half (a :: s) = half s := by
  unfold even at h
  simp only [half, List.length_cons, show (s.length+1)/2 = s.length/2 by omega]

@[simp] theorem half_pair (s : Word) (a b : Bool) : half (pair s a b) = half s / 2 := by
  simp only [pair, half, List.length_cons,
    show (s.length+1+1)/2 = s.length/2+1 by omega, pow_succ, mul_inv, div_eq_mul_inv]

theorem half_vanish : GoesToZero half := by
  intro r hr
  obtain ⟨n, hn⟩ := exists_nat_gt r⁻¹
  refine ⟨2*n, fun s hs => ?_⟩
  have p : ∀ k : ℕ, (k:ℝ) + 1 ≤ 2^k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      have k0 : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
      linarith
  have hi : (n:ℝ) ≤ ↑(s.length / 2) := Nat.cast_le.mpr (by omega)
  have gg : r⁻¹ < (2:ℝ)^(s.length/2) := by linarith [p (s.length/2)]
  exact (inv_lt_comm₀ (by positivity : 0 < (2:ℝ)^(s.length/2)) hr).mpr gg

abbrev V (T : Tree) := value T half
variable {T S : Tree} {s : Word}

theorem V_nn (T : Tree) (s : Word) : 0 ≤ V T s := value_nn half_nn _
theorem V_cap (T : Tree) (s : Word) : V T s ≤ half s := value_le half_nn (.stop _)
theorem V_zero (h : ¬T s) : V T s = 0 := value_empty half_nn h
theorem V_pos_mem (h : 0 < V T s) : T s := live_sub half_nn s h

def total (T : Tree) (s : Word) : ℝ :=
  (V T (pair s false false) + V T (pair s false true)) +
  (V T (pair s true false) + V T (pair s true true))

theorem V_bound (T : Tree) (s : Word) : V T s ≤ total T s :=
  (value_split_le half_nn s).trans
    (add_le_add (value_split_le half_nn _) (value_split_le half_nn _))

theorem V_mark (hd : Down T) (he : even s) (a : Bool) :
    V T (a :: s) = V T (pair s a false) + V T (pair s a true) := by
  by_cases h : T (a :: s)
  · rw [V, value_eq half_nn h, half_mark he, min_eq_right]
    · rfl
    · have e := add_le_add (V_cap T (pair s a false)) (V_cap T (pair s a true))
      rw [half_pair, half_pair, add_halves] at e
      exact e
  · rw [V_zero h, V_zero (show ¬ T (pair s a false) from fun g => h (hd _ _ g)),
      V_zero (show ¬ T (pair s a true) from fun g => h (hd _ _ g)), zero_add]

theorem V_min (hd : Down T) (he : even s) (h : T s) :
    V T s = min (half s) (total T s) := by
  have p : V T s = min (half s) (V T (false :: s) + V T (true :: s)) :=
    value_eq half_nn h
  rw [p, V_mark hd he, V_mark hd he]
  rfl

theorem V_sum (hd : Down T) (he : even s) (h : T s)
    (sum : total T s ≤ half s) : V T s = total T s := by
  rw [V_min hd he h, min_eq_right sum]

theorem keep_two (inc : Below S T) (heq : V S s = V T s)
    (hsum : V T s = total T s) :
    ∀ a b, V S (pair s a b) = V T (pair s a b) := by
  have m := fun a b => show V S (pair s a b) ≤ V T (pair s a b) from
    value_mono half_nn inc _
  have g := V_bound S s
  rw [heq, hsum] at g
  unfold total at g
  intro a b
  cases a <;> cases b <;>
    linarith [m false false, m false true, m true false, m true true]
end SecondPath

#print axioms SecondPath.even_pair
#print axioms SecondPath.half_pos
#print axioms SecondPath.half_nn
#print axioms SecondPath.half_root
#print axioms SecondPath.half_mark
#print axioms SecondPath.half_pair
#print axioms SecondPath.half_vanish
#print axioms SecondPath.V_nn
#print axioms SecondPath.V_cap
#print axioms SecondPath.V_zero
#print axioms SecondPath.V_pos_mem
#print axioms SecondPath.V_bound
#print axioms SecondPath.V_mark
#print axioms SecondPath.V_min
#print axioms SecondPath.V_sum
#print axioms SecondPath.keep_two
