import DimSame
import DimRows

/-!
# An explicit double test via a dimension-preserving perfect subtree

Announce a length n once, at the first stage at least n by which
every smaller candidate witness has failed. All tests at a stage
are bounded. This converts any existential-universal table to the
finiteness test read from an arbitrary output.
-/
namespace SecondPath.Protocol
open Machine
variable {r : Table} {i j k n t : ℕ}

def killed (r : Table) (i n t : ℕ) : Bool :=
  decide (n ≤ t ∧ ∀ j < n, ∃ k ≤ t, r i j k = false)
def signal (r : Table) (i t : ℕ) : Bool :=
  decide (∃ n ≤ t, killed r i n t = true ∧ ∀ u < t, killed r i n u = false)

theorem killed_le (h : killed r i n t = true) : n ≤ t := by
  simp only [killed, decide_eq_true_eq] at h
  exact h.1

theorem once (a : killed r i n t = true) (b : ∀ u < k, killed r i n u = false) :
    t ≥ k := by
  by_contra! h
  rw [b _ h] at a
  contradiction

theorem bounded_signals (r : Table) (i j : ℕ) :
    ∃ K, ∀ n < j, ∀ t ≥ K, killed r i n t = true →
        (∀ u < t, killed r i n u = false) → False := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨K,hK⟩ := ih
    by_cases a : ∃ t, killed r i j t = true
    · obtain ⟨u,e⟩ := a
      refine ⟨K+u+1,?_⟩
      intro n hn t ht b c
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl|d
      · have := once e c
        omega
      exact hK _ d _ (by omega) b c
    refine ⟨K,?_⟩
    intro n hn t ht b c
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl|d
    · exact a ⟨t,b⟩
    exact hK _ d _ ht b c

theorem killed_later (h : ¬ ∃ j, ∀ t, r i j t = true) (n : ℕ) :
    ∃ m, ∀ j < n, ∃ k ≤ m, r i j k = false := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := ih
    have b : ¬∀ t, r i n t = true := fun a => h ⟨_,a⟩
    obtain ⟨t,ht⟩ := not_forall.mp b
    refine ⟨m+t,?_⟩
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|d
    · exact ⟨t,by omega,by simpa using ht⟩
    obtain ⟨k,hk,b⟩ := hm j d
    exact ⟨k,by omega,b⟩

theorem signal_spec (r : Table) (i : ℕ) :
    FiniteRow (signal r) i ↔ ∃ j, ∀ t, r i j t = true := by
  constructor
  · rintro ⟨n,h⟩
    by_contra a
    obtain ⟨m,hm⟩ := killed_later a n
    have ex : ∃ t, killed r i n t = true := by
      refine ⟨n+m,?_⟩
      simp only [killed,decide_eq_true_eq]
      refine ⟨by omega,?_⟩
      intro j hj
      obtain ⟨k,hk,b⟩ := hm _ hj
      exact ⟨k,by omega,b⟩
    have b := Nat.find_spec ex
    have le := killed_le b
    have z : signal r i (Nat.find ex) = true := by
      simp only [signal,decide_eq_true_eq]
      refine ⟨n,le,b,?_⟩
      intro k hk
      simpa using Nat.find_min ex hk
    rw [h _ le] at z
    contradiction
  · rintro ⟨j,good⟩
    obtain ⟨K,hK⟩ := bounded_signals r i (j+1)
    refine ⟨K,?_⟩
    intro t ht
    cases sig : signal r i t
    · rfl
    exfalso
    simp only [signal,decide_eq_true_eq] at sig
    obtain ⟨n,_,b,c⟩ := sig
    have z : j < n := by
      by_contra! ne
      exact hK n (by omega) t ht b c
    simp only [killed,decide_eq_true_eq] at b
    obtain ⟨k,_,u⟩ := b.2 _ z
    rw [good] at u
    contradiction

theorem dimension_reads (r : Table) :
    let T := coding (signal r)
    Down T ∧ (∀ s, T s ↔ ∀ t, Protocol.check (signal r) t s = true) ∧
    Rich T ∧ value T unitCost [] = 0 ∧
    (∃ S, Perfect S ∧ Below S T ∧ Rich S) ∧
    (∀ S, Perfect S → Below S T → Rich S →
      (∀ i, ∃ s, Walk S i s) ∧ ∀ i s, Walk S i s →
        (S (askYes s) ↔ ∃ j, ∀ t, r i j t = true) ∧
        (S (askYes s) → ∃ j, hit S (askYes s) j ∧ ∀ k, hit S (askYes s) k → k=j)) := by
  intro T
  obtain ⟨a,b,c,d,e,h⟩ := full_dimension_instance (signal r)
  refine ⟨a,b,c,d,e,?_⟩
  intro S p u f
  obtain ⟨w,g⟩ := h S p u f
  exact ⟨w,fun i s z => ⟨(g i s z).1.trans (signal_spec r i),(g i s z).2⟩⟩
end SecondPath.Protocol

#print axioms SecondPath.Protocol.killed_le
#print axioms SecondPath.Protocol.once
#print axioms SecondPath.Protocol.bounded_signals
#print axioms SecondPath.Protocol.killed_later
#print axioms SecondPath.Protocol.signal_spec
#print axioms SecondPath.Protocol.dimension_reads
