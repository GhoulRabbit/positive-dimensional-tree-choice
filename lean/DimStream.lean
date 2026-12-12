import DimCut
import Mathlib.Data.Nat.Pairing

/-!
# Cantor space and finite observation

A closed predicate is given extensionally. Its complement must have
finite witnesses. All finite lists store the newest bit at the head.
-/
namespace SecondPath
abbrev Bits := ℕ → Bool
abbrev Body := Bits → Prop

def Same (x y : Bits) (n : ℕ) : Prop := ∀ i, i < n → x i = y i

def seg (x : Bits) : ℕ → Word
  | 0 => []
  | n+1 => x n :: seg x n

def thru (T : Tree) (x : Bits) := ∀ n, T (seg x n)
def stem (C : Body) (s : Word) := ∃ x, C x ∧ seg x s.length = s
def Closed (C : Body) := ∀ x, ¬C x → ∃ n, ∀ y, Same x y n → ¬C y
def Near (C : Body) (x : Bits) (n : ℕ) : Body := fun y => C y ∧ Same x y n

variable {x y z : Bits} {n m : ℕ} {C D : Body}
theorem Same.refl (x : Bits) (n : ℕ) : Same x x n := fun _ _ => rfl
theorem Same.symm (h : Same x y n) : Same y x n := fun i hi => (h i hi).symm
theorem Same.trans (h : Same x y n) (g : Same y z n) : Same x z n :=
  fun i hi => (h i hi).trans (g i hi)
theorem Same.cut (h : Same x y n) (k : m ≤ n) : Same x y m :=
  fun i hi => h i (hi.trans_le k)

@[simp] theorem seg_len (x : Bits) (n : ℕ) : (seg x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [seg, ih]

theorem same_seg : Same x y n ↔ seg x n = seg y n := by
  induction n with
  | zero => exact ⟨fun _ => rfl, fun _ i hi => by omega⟩
  | succ n ih =>
    rw [seg, seg, List.cons.injEq, ← ih]
    refine ⟨fun h => ⟨h n (by omega), h.cut (by omega)⟩, ?_⟩
    rintro ⟨h, g⟩ i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with k | rfl
    · exact g _ k
    · exact h

theorem stem_down (C : Body) : Down (stem C) := by
  rintro b s ⟨x, hx, h⟩
  rw [List.length_cons, seg, List.cons.injEq] at h
  exact ⟨x, hx, h.2⟩

theorem branch (hc : Closed C) : thru (stem C) x ↔ C x := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨n, k⟩ := hc x hn
    obtain ⟨y, hy, e⟩ := h n
    rw [seg_len] at e
    exact k y (same_seg.mpr e.symm) hy
  · intro h n
    exact ⟨x, h, by rw [seg_len]⟩

theorem closed_thru (T : Tree) : Closed (thru T) := by
  intro x hn
  obtain ⟨n, h⟩ := not_forall.mp hn
  refine ⟨n, fun y hy g => h ?_⟩
  rw [same_seg.mp hy]
  exact g _

def zeros : Bits := fun _ => false
def First (x : Bits) (n : ℕ) : Prop := x n = true ∧ Same x zeros n

theorem First.unique (h : First x n) (k : First x m) : n = m := by
  rcases lt_trichotomy n m with p | p | p
  · exact Bool.false_ne_true ((k.2 n p).symm.trans h.1) |>.elim
  · exact p
  · exact Bool.false_ne_true ((h.2 m p).symm.trans k.1) |>.elim

theorem First.transfer (h : First x n) (k : Same x y (n+1)) : First y n :=
  ⟨(k n (by omega)).symm.trans h.1, (k.symm.cut (by omega)).trans h.2⟩

theorem has_first (h : x ≠ zeros) : ∃ n, First x n := by
  have ex : ∃ i, x i = true := by
    by_contra g
    exact h (funext fun i => Bool.eq_false_iff.mpr (fun e => g ⟨i, e⟩))
  exact ⟨Nat.find ex, Nat.find_spec ex,
    fun _ hi => Bool.eq_false_iff.mpr (Nat.find_min ex hi)⟩

def after (n : ℕ) (x : Bits) : Bits := fun i => x (n+1+i)
def column (n : ℕ) (x : Bits) : Bits :=
  fun i => if i < n then false else if i = n then true else x (i-(n+1))

theorem first_column (n : ℕ) (x : Bits) : First (column n x) n :=
  ⟨by simp [column], fun i hi => by simp [column, hi, zeros]⟩

@[simp] theorem tail_column (n : ℕ) (x : Bits) : after n (column n x) = x := by
  funext i
  have a : ¬ n+1+i < n := by omega
  have b : n+1+i ≠ n := by omega
  simp [column, after, a, b]

theorem Same.tail (h : Same x y (n+1+m)) : Same (after n x) (after n y) m :=
  fun i hi => h _ (by omega)

theorem First.unfold (h : First x n) : x = column n (after n x) := by
  funext i
  rcases lt_trichotomy i n with k | rfl | k
  · simpa [column, zeros, k] using h.2 i k
  · simp [column, h.1]
  · simp [column, after, k.ne', Nat.add_sub_of_le (show n+1 ≤ i by omega),
      show ¬ i < n by omega]
end SecondPath

#print axioms SecondPath.Same.refl
#print axioms SecondPath.Same.symm
#print axioms SecondPath.Same.trans
#print axioms SecondPath.Same.cut
#print axioms SecondPath.seg_len
#print axioms SecondPath.same_seg
#print axioms SecondPath.stem_down
#print axioms SecondPath.branch
#print axioms SecondPath.closed_thru
#print axioms SecondPath.First.unique
#print axioms SecondPath.First.transfer
#print axioms SecondPath.has_first
#print axioms SecondPath.first_column
#print axioms SecondPath.tail_column
#print axioms SecondPath.Same.tail
#print axioms SecondPath.First.unfold
