import DimSparse
import DimChoice

/-!
# Zero fair-coin content without countable subadditivity

First kill every occupied column by its infinitely many fixed digits.
The remaining zero spine can be stopped arbitrarily far out.
-/
noncomputable section
namespace SecondPath
open Finset
open scoped Classical
variable {C : Body} {s : Word} {M : ℕ → Prop}

def Fixed (C : Body) (s : Word) (M : ℕ → Prop) :=
  ∀ x, C x → seg x s.length = s → ∀ i, M i → x i = false

theorem Fixed.child (h : Fixed C s M) (b : Bool) : Fixed C (b :: s) M := by
  intro x hx e
  rw [List.length_cons,seg,List.cons.injEq] at e
  exact h x hx e.2

theorem Fixed.absent (h : Fixed C s M) (p : M s.length) : ¬ stem C (true :: s) := by
  rintro ⟨x,hx,e⟩
  rw [List.length_cons,seg,List.cons.injEq] at e
  exact Bool.false_ne_true ((h x hx e.2 _ p).symm.trans e.1)

theorem pins_mono (M : ℕ → Prop) : Monotone (pins M) := by
  intro m n h
  apply card_le_card
  exact filter_subset_filter M (range_mono h)

theorem unit_nn (s : Word) : 0 ≤ unitCost s := (dyad_pos _).le

theorem Fixed.pay (h : Fixed C s M) (k : ℕ) (hk : s.length ≤ k) :
    value (stem C) unitCost s ≤ dyad (s.length + (pins M k - pins M s.length)) := by
  suffices ∀ n (t : Word), t.length+n=k → Fixed C t M →
      value (stem C) unitCost t ≤ dyad (t.length + (pins M k - pins M t.length)) from
    this (k-s.length) s (by omega) h
  intro n
  induction n with
  | zero =>
    intro t e _
    have a : k = t.length := by omega
    rw [a,Nat.sub_self,Nat.add_zero]
    exact value_le unit_nn (.stop t)
  | succ n ih =>
    intro t e g
    have l := ih (false :: t) (by simp;omega) (g.child _)
    have r := ih (true :: t) (by simp;omega) (g.child _)
    apply (value_split_le unit_nn t).trans
    simp only [List.length_cons,pins_step] at l r
    by_cases p : M t.length
    · rw [value_empty unit_nn (g.absent p),add_zero]
      have m := pins_mono M (show t.length+1 ≤ k by omega)
      rw [pins_step,if_pos p] at m
      rw [if_pos p,show t.length+1+(pins M k-(pins M t.length+1)) =
        t.length + (pins M k-pins M t.length) by omega] at l
      exact l
    · have a := add_le_add l r
      simp only [if_neg p,Nat.add_zero] at a
      rw [show t.length+1+(pins M k-pins M t.length) =
        t.length+(pins M k-pins M t.length)+1 by omega,dyad_step,add_halves] at a
      exact a

theorem Fixed.null (h : Fixed C s M) (u : ∀ k, ∃ j, k ≤ j ∧ M j) :
    value (stem C) unitCost s = 0 := by
  have big : ∀ n : ℕ, ∃ k, s.length ≤ k ∧ pins M s.length + n ≤ pins M k := by
    intro n
    induction n with
    | zero => exact ⟨s.length,le_rfl,le_rfl⟩
    | succ n ih =>
      obtain ⟨k,l,m⟩ := ih
      obtain ⟨j,hj,p⟩ := u k
      have mm := pins_mono M hj
      exact ⟨j+1,by omega,by rw [pins_step,if_pos p]; omega⟩
  refine le_antisymm ?_ (value_nn unit_nn _)
  by_contra! hp
  obtain ⟨n,hn⟩ := dyad_small hp
  obtain ⟨k,l,m⟩ := big n
  exact (not_le.mpr hn) ((h.pay k l).trans (dyad_anti (by omega)))

theorem null_columns (E : Allowed) (L : Body) (u : ∀ k, ∃ j, k ≤ j ∧ ∀ x, L x → x j = false) :
    NullBody (Columns E L) := by
  let T := stem (Columns E L)
  have col (k : ℕ) : value T unitCost (true :: seg zeros k) = 0 := by
    let H := fun i => ∃ j, i = k+1+j ∧ ∀ x, L x → x j = false
    have p : Fixed (Columns E L) (true :: seg zeros k) H := by
      intro x hx e i hi
      rw [List.length_cons,seg_len,seg,List.cons.injEq] at e
      have g := (hx k ⟨e.1,same_seg.mpr e.2⟩).2
      obtain ⟨j,rfl,f⟩ := hi
      exact f _ g
    exact p.null (fun n => by
      obtain ⟨j,hj,q⟩ := u n
      exact ⟨k+1+j,by omega,j,rfl,q⟩)
  have chase (n : ℕ) : value T unitCost [] ≤ value T unitCost (seg zeros n) := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have e := ih.trans (value_split_le unit_nn _)
      rw [col,add_zero] at e
      exact e
  change value T unitCost [] = 0
  refine le_antisymm ?_ (value_nn unit_nn _)
  by_contra! hp
  obtain ⟨n,hn⟩ := dyad_small hp
  have h := (chase n).trans (value_le unit_nn (.stop (seg zeros n)))
  rw [unitCost,seg_len] at h
  exact not_le.mpr hn h
end SecondPath

#print axioms SecondPath.Fixed.child
#print axioms SecondPath.Fixed.absent
#print axioms SecondPath.pins_mono
#print axioms SecondPath.unit_nn
#print axioms SecondPath.Fixed.pay
#print axioms SecondPath.Fixed.null
#print axioms SecondPath.null_columns
