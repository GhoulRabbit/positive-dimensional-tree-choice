import DimTail
import DimLocal
import DimNull
import DimReverse

/-!
# The two-point input, its negative code and the uniform decoder

A predicate on numbers is named by tests indexed by a second number.
An input tree U can be queried on any finite word.
The proof never queries the pruned tree of a closed set to construct
a negative name. That tree occurs only in the geometric statements.
-/
namespace SecondPath

abbrev Exclusions := ℕ → ℕ → Bool
def survives (p : Exclusions) (k : ℕ) := ∀ i, p k i = true

def checkAt (p : Exclusions) (U : Tree) (x : Bits) (k i : ℕ) : Prop :=
  First x k → p k.unpair.1 i = true ∧ U (seg (project (after k x)) i) ∧
    after k x (pos (2*i+1)) = false

def inspected (k i : ℕ) := k+1+(pos (2*i+1)+1)

variable {x y : Bits} {k i : ℕ} {U : Tree} {p : Exclusions}

theorem finite_read (e : Same x y (inspected k i)) (h : checkAt p U x k i) :
    checkAt p U y k i := by
  intro g
  have m : Same x y (k+1+(pos (2*i+1)+1)) := e
  have t := m.tail
  have f : Same x y (k+1) := m.cut (Nat.le_add_right _ _)
  obtain ⟨a,b,c⟩ := h (g.transfer f.symm)
  have e' := project_same (n := i) (t.cut
    (show pos (2*i) ≤ pos (2*i+1)+1 from
     (pos_mono (Nat.lt_succ_self (2*i))).le.trans (Nat.le_succ _)))
  exact ⟨a, by rw [← same_seg.mp e']; exact b,
    (t _ (Nat.lt_succ_self _)).symm.trans c⟩

theorem checks : (∀ k i, checkAt p U x k i) ↔ Columns (survives p) (Tail U) x := by
  constructor
  · intro h k g
    exact ⟨fun i => (h k i g).1, fun i => (h k i g).2.1,fun i => (h k i g).2.2⟩
  · intro h k i g
    exact ⟨(h k g).1 i,(h k g).2.1 i,(h k g).2.2 i⟩

theorem first_tests (x : Bits) (k : ℕ) :
    First x k ↔ x k = true ∧ ∀ j < k, x j = false := Iff.rfl

/-- The forward map in negative representation, for a boolean tree oracle. -/
def test (p : Exclusions) (u : Word → Bool) (x : Bits) (k i : ℕ) : Bool :=
  decide ((x k = true ∧ ∀ j < k, x j = false) →
    p k.unpair.1 i = true ∧ u (seg (project (after k x)) i) = true ∧
    after k x (pos (2*i+1)) = false)

theorem test_spec (p : Exclusions) (u : Word → Bool) (x : Bits) (k i : ℕ) :
    test p u x k i = true ↔ checkAt p (fun t => u t = true) x k i := by
  unfold test
  rw [decide_eq_true_eq]
  exact Iff.rfl

theorem lower_instance {E : Allowed} (e : ∃ i, E i) (p : ∃ x, thru U x) :
    Closed (Columns E (Tail U)) ∧
    Columns E (Tail U) zeros ∧ Perfect (OracleTree E U) ∧
    NullBody (Columns E (Tail U)) ∧ LocalFull (Columns E (Tail U)) :=
  ⟨closed_columns E (tail_closed U),marked _ _,
   local_perfect (columns_rich e p) (marked _ _),null_columns E _ (tail_zeros U),
   columns_rich e p⟩

theorem recover {E : Allowed} (hx : thru (OracleTree E U) x)
    (hy : thru (OracleTree E U) y) (g : x ≠ y) :
    ∃ n b k, (∀ m ≥ n, scan x y m = some (b,k)) ∧
       E k.unpair.1 ∧ thru U (project (after k (side x y b))) := by
  obtain ⟨n,b,k,hk⟩ := terminates g
  have closed := closed_columns E (tail_closed U)
  obtain ⟨a,b',_⟩ := decode ((branch closed).mp hx) ((branch closed).mp hy) hk
  exact ⟨n,b,k,scan_stable hk,a,b'⟩

theorem recover_checks (hx : ∀ k i, checkAt p U x k i)
    (hy : ∀ k i, checkAt p U y k i) (g : x ≠ y) :
    ∃ n b k, (∀ m ≥ n, scan x y m = some (b,k)) ∧
      (∀ i, p k.unpair.1 i = true) ∧ thru U (project (after k (side x y b))) := by
  have closed := closed_columns (survives p) (tail_closed U)
  exact recover ((branch closed).mpr (checks.mp hx)) ((branch closed).mpr (checks.mp hy)) g
end SecondPath

#print axioms SecondPath.finite_read
#print axioms SecondPath.checks
#print axioms SecondPath.first_tests
#print axioms SecondPath.test_spec
#print axioms SecondPath.lower_instance
#print axioms SecondPath.recover
#print axioms SecondPath.recover_checks
