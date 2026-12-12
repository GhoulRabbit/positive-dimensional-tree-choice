import DimForcing
import DimStream

/-!
# A finite reversal with no choice of a path in the input tree

Every cut has a finite threshold. A single input word long enough
for that cut suffices to pay for it. The threshold depends on the
cut derivation. No infinite compatible sequence is used.
-/
namespace SecondPath

local instance (s : Word) : Decidable (even s) := inferInstanceAs (Decidable (s.length % 2 = 0))

def readBits : Word → Word
  | [] => []
  | a :: t => if even t then a :: readBits t else readBits t

def periodic (T : Tree) : Tree := fun s => T (readBits s)
def takeEven (x : Bits) : Bits := fun n => x (2*n)
def Tall (T : Tree) : Prop := ∀ n, ∃ t, T t ∧ n ≤ t.length

theorem periodic_down {T : Tree} (hd : Down T) : Down (periodic T) := by
  intro a t h
  unfold periodic at *
  rw [readBits] at h
  split at h
  · exact hd _ _ h
  · exact h

theorem strip_pair {s : Word} (he : even s) (a b : Bool) :
    readBits (pair s a b) = a :: readBits s := by
  have k : ¬even (a :: s) := by
    unfold even at *
    rw [List.length_cons]
    omega
  simp [pair,readBits,k,he]

theorem seg_take (x : Bits) (n : ℕ) : readBits (seg x (2*n)) = seg (takeEven x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    have h : even (seg x (2*n)) := by rw [even,seg_len]; omega
    change readBits (pair (seg x (2*n)) (x (2*n)) (x (2*n+1))) = _
    rw [strip_pair h,ih]
    rfl

theorem periodic_path {T : Tree} {x : Bits} (h : thru (periodic T) x) :
    thru T (takeEven x) := by
  intro n
  rw [← seg_take]
  exact h _

theorem half_free {s : Word} (h : ¬ even s) (b : Bool) :
    half (b :: s) = half s / 2 := by
  unfold even at h
  simp only [half, List.length_cons, show (s.length+1)/2 = s.length/2+1 by omega,
    pow_succ, mul_inv, div_eq_mul_inv]

theorem longer {s t : Word} (h : Above s t) (e : s.length < t.length) :
    ∃ a, Above (a :: s) t := by
  obtain ⟨u,rfl⟩ := h
  induction u using List.reverseRecOn with
  | nil => exact (lt_irrefl _ e).elim
  | append_singleton u a _ => exact ⟨a,u,by simp⟩

def Long (T : Tree) (s : Word) (n : ℕ) : Prop :=
  ∃ t, T t ∧ Above s t ∧ n ≤ t.length

theorem finite_threshold {T : Tree} (hd : Down T) {s : Word} {c : ℝ}
    (h : Cut (periodic T) half s c) :
    ∃ n, Long T (readBits s) n → half s ≤ c := by
  induction h with
  | stop => exact ⟨0,fun _ => le_rfl⟩
  | empty s miss =>
    refine ⟨0,?_⟩
    rintro ⟨t,ht,above,_⟩
    exact False.elim (miss (hd.suffix above ht))
  | @join s a b l r il ir =>
    obtain ⟨m,hl⟩ := il
    obtain ⟨n,hr⟩ := ir
    refine ⟨m+n+(readBits s).length+1,?_⟩
    rintro ⟨t,ht,u,k⟩
    by_cases e : even s
    · obtain ⟨d,hd'⟩ := longer u (by omega)
      cases d
      · rw [readBits,if_pos e,half_mark e] at hl
        exact (hl ⟨t,ht,hd',by omega⟩).trans (le_add_of_nonneg_right (r.nn half_nn))
      · rw [readBits,if_pos e,half_mark e] at hr
        exact (hr ⟨t,ht,hd',by omega⟩).trans (le_add_of_nonneg_left (l.nn half_nn))
    · rw [readBits,if_neg e,half_free e] at hl hr
      have h' := add_le_add (hl ⟨t,ht,u,by omega⟩) (hr ⟨t,ht,u,by omega⟩)
      rwa [add_halves] at h'

theorem periodic_bound {T : Tree} (hd : Down T) (h : Tall T) :
    Bound (periodic T) half [] 1 := by
  intro c hc
  obtain ⟨n,k⟩ := finite_threshold hd hc
  obtain ⟨t,ht,g⟩ := h n
  rw [← half_root]
  exact k ⟨t,ht,⟨t,(List.append_nil t).symm⟩,g⟩
end SecondPath

#print axioms SecondPath.periodic_down
#print axioms SecondPath.strip_pair
#print axioms SecondPath.seg_take
#print axioms SecondPath.periodic_path
#print axioms SecondPath.half_free
#print axioms SecondPath.longer
#print axioms SecondPath.finite_threshold
#print axioms SecondPath.periodic_bound
