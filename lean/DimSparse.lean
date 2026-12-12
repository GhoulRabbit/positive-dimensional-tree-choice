import DimHalf
import DimStream
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Finset.Range

/-!
# Sparse constraints and finite cut bounds for large subcubes

We work with the exponents 1 - 1/d for d ≥ 2 and round them up.
The resulting estimates also pay every smaller rational exponent
with the downward rounding used in the article.
-/
noncomputable section
namespace SecondPath
open Finset
open scoped Classical

def dyad (n : ℕ) : ℝ := (1/2 : ℝ)^n
def unitCost (s : Word) := dyad s.length
def exponent (d : ℕ) (s : Word) := dyad (s.length - s.length/d)
def FullDim (C : Body) : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ k, Bound (stem C) (exponent d) [] (dyad k)
def LocalFull (C : Body) : Prop := ∀ x, C x → ∀ n, FullDim (Near C x n)
def NullBody (C : Body) : Prop := value (stem C) unitCost [] = 0

theorem dyad_pos (n : ℕ) : 0 < dyad n := by unfold dyad; positivity
theorem dyad_anti {i j : ℕ} (h : i ≤ j) : dyad j ≤ dyad i :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h
theorem dyad_step (n : ℕ) : dyad (n+1) = dyad n / 2 := by
  simp only [dyad,pow_succ,div_eq_mul_inv,one_mul]
theorem dyad_small {r : ℝ} (hr : 0 < r) : ∃ k, dyad k < r := by
  obtain ⟨n,hn⟩ := half_vanish r hr
  have h := hn (List.replicate n false) (by simp)
  unfold half at h
  simp only [List.length_replicate] at h
  exact ⟨n/2, by simpa [dyad,one_div_pow] using h⟩

def pins (M : ℕ → Prop) (n : ℕ) := ((range n).filter M).card
theorem pins_le (M : ℕ → Prop) (n : ℕ) : pins M n ≤ n :=
  (card_filter_le _ _).trans (card_range n).le
@[simp] theorem pins_zero (M : ℕ → Prop) : pins M 0 = 0 := by simp [pins]
theorem pins_step (M : ℕ → Prop) (n : ℕ) :
    pins M (n+1) = pins M n + if M n then 1 else 0 := by
  unfold pins
  rw [range_add_one,filter_insert]
  by_cases k : M n <;> simp [k]

def pos (i : ℕ) := 2^(i+2)
theorem pos_mono : StrictMono pos := by
  intro i j h
  exact pow_lt_pow_right₀ (show 1 < (2:ℕ) by decide) (Nat.add_lt_add_right h _)

theorem pos_sq (i : ℕ) : i*i ≤ pos i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    by_cases k : i < 3
    · have t : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases t with rfl | rfl | rfl <;> decide
    · have g : 2*i+1 ≤ i*i := by nlinarith
      have f : pos (i+1) = pos i * 2 := pow_succ _ _
      rw [f]
      nlinarith

def sparse (b o : ℕ) (k : ℕ) := k < b ∨ ∃ i, k = o + pos i

theorem sparse_bound (b o d n : ℕ) (hd : 0 < d) :
    pins (sparse b o) n ≤ n/d + (b+d+1) := by
  let A := range b
  let B := (range (n/d+d+1)).image (fun i => o + pos i)
  have h : (range n).filter (sparse b o) ⊆ A ∪ B := by
    intro k hk
    obtain ⟨kn, h⟩ := mem_filter.mp hk
    rw [mem_range] at kn
    rcases h with h | ⟨i,rfl⟩
    · exact mem_union_left _ (mem_range.mpr h)
    apply mem_union_right
    apply mem_image.mpr
    refine ⟨i,mem_range.mpr ?_,rfl⟩
    by_cases e : i < d
    · exact e.trans_le ((Nat.le_add_left _ _).trans (Nat.le_succ _))
    have hle : i*d ≤ i*i := Nat.mul_le_mul_left _ (by omega)
    have lt := (Nat.le_div_iff_mul_le hd).mpr
      ((hle.trans (pos_sq i)).trans (show pos i ≤ n by omega))
    omega
  have g : B.card ≤ n/d+d+1 := card_image_le.trans (card_range _).le
  have a : A.card = b := card_range _
  exact (card_le_card h).trans ((card_union_le _ _).trans (by omega))

def Cube (M : ℕ → Prop) (x : Bits) : Body := fun y => ∀ i, M i → y i = x i
def freedom (M : ℕ → Prop) (n : ℕ) := n - pins M n

theorem free_pin {M : ℕ → Prop} {n : ℕ} (h : M n) :
    freedom M (n+1) = freedom M n := by
  simp [freedom,pins_step,h]
theorem free_step {M : ℕ → Prop} {n : ℕ} (h : ¬M n) :
    freedom M (n+1) = freedom M n + 1 := by
  have k := pins_le M n
  simp only [freedom,pins_step,if_neg h]
  omega
end SecondPath

#print axioms SecondPath.dyad_pos
#print axioms SecondPath.dyad_anti
#print axioms SecondPath.dyad_step
#print axioms SecondPath.dyad_small
#print axioms SecondPath.pins_le
#print axioms SecondPath.pins_zero
#print axioms SecondPath.pins_step
#print axioms SecondPath.pos_mono
#print axioms SecondPath.pos_sq
#print axioms SecondPath.sparse_bound
#print axioms SecondPath.free_pin
#print axioms SecondPath.free_step
