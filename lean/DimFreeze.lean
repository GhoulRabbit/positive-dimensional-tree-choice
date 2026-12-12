import DimCompact

/-!
# Countable parallel choice with empty candidate coordinates

The viability bit for a finite clopen approximation is its finite
nonemptiness test. Every original nonempty intersection is preserved.
A single binary sequence names the entire list of substitute answers.
-/
noncomputable section
namespace SecondPath
def Nested (A : ℕ → Body) := ∀ n x, A (n+1) x → A n x
def Has (P : Body) := ∃ x, P x

theorem Nested.earlier {A : ℕ → Body} (e : Nested A)
    {n m : ℕ} (h : n ≤ m) {x : Bits} (a : A m x) : A n x := by
  induction m,h using Nat.le_induction with
  | base => exact a
  | succ m _ ih => exact ih (e m x a)

theorem intersection {A : ℕ → Body} (e : Nested A) (hc : ∀ i, Closed (A i))
    (p : ∀ i, Has (A i)) : Has (fun x => ∀ i, A i x) := by
  let f := fun i => (p i).choose
  refine ⟨clusterPoint f,?_⟩
  intro i
  by_contra k
  obtain ⟨n,h⟩ := hc i _ k
  obtain ⟨j,le,g⟩ := clusters f n i
  exact h (f j) g (e.earlier le (p j).choose_spec)

structure Family where
  A : ℕ → Body
  nested : Nested A
  closed : ∀ n, Closed (A n)
  start : Has (A 0)
  viable : ℕ → Bool
  test : ∀ i, viable i = true ↔ Has (A i)

namespace Family
variable (F : Family)

def freeze : ℕ → Body
  | 0 => F.A 0
  | i+1 => if F.viable (i+1) then F.A (i+1) else freeze i

def Legal (x : Bits) := ∀ i, F.A i x
def Substitute (x : Bits) := ∀ i, F.freeze i x

theorem keeps (i : ℕ) (x : Bits) (h : F.A i x) : F.freeze i x := by
  cases i with
  | zero => exact h
  | succ i => rwa [freeze,if_pos ((F.test _).mpr ⟨x,h⟩)]

theorem decreases : Nested F.freeze := by
  intro i x h
  rw [freeze] at h
  split at h
  · exact F.keeps i x (F.nested i x h)
  · exact h

theorem closed_freeze (i : ℕ) : Closed (F.freeze i) := by
  induction i with
  | zero => exact F.closed _
  | succ i ih =>
    rw [freeze]
    split
    · exact F.closed _
    · exact ih

theorem inhabited_freeze (i : ℕ) : Has (F.freeze i) := by
  induction i with
  | zero => exact F.start
  | succ i ih =>
    rw [freeze]
    split
    next h => exact (F.test _).mp h
    next => exact ih

theorem nonempty : Has F.Substitute :=
  intersection F.decreases F.closed_freeze F.inhabited_freeze

theorem unchanged (h : Has F.Legal) : F.Substitute = F.Legal := by
  obtain ⟨x,hx⟩ := h
  funext y
  apply propext
  refine ⟨fun g i => ?_, fun g i => F.keeps i y (g i)⟩
  have v := (F.test i).mpr ⟨x,hx i⟩
  have k := g i
  cases i with
  | zero => exact k
  | succ i => rwa [freeze,if_pos v] at k

theorem legal_iff : Has F.Legal ↔ ∀ i, F.viable i = true := by
  constructor
  · rintro ⟨x,h⟩ i
    exact (F.test _).mpr ⟨x,h i⟩
  · exact fun h => intersection F.nested F.closed (fun i => (F.test _).mp (h i))
end Family

def rowBits (x : Bits) (i : ℕ) : Bits := fun j => x (Nat.pair i j)
def combined (A : ℕ → Family) (x : Bits) := ∀ i, (A i).Substitute (rowBits x i)

theorem combined_has (A : ℕ → Family) : Has (combined A) := by
  let f i := (A i).nonempty.choose
  let x : Bits := fun n => f n.unpair.1 n.unpair.2
  refine ⟨x, fun i => ?_⟩
  have h : rowBits x i = f i := by funext j; simp [rowBits,x]
  rw [h]
  exact (A i).nonempty.choose_spec

theorem combined_closed (A : ℕ → Family) : Closed (combined A) := by
  intro x hx
  obtain ⟨i,h⟩ := not_forall.mp hx
  obtain ⟨k,g⟩ := not_forall.mp h
  obtain ⟨n,hn⟩ := (A i).closed_freeze k _ g
  have bound (m : ℕ) : ∃ b, ∀ j < m, Nat.pair i j < b := by
    induction m with
    | zero => exact ⟨0,fun j hj => by omega⟩
    | succ m ih =>
      obtain ⟨a,ha⟩ := ih
      refine ⟨a+Nat.pair i m+1,?_⟩
      intro j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with p | rfl
      · have := ha j p
        omega
      · omega
  obtain ⟨b,hb⟩ := bound n
  exact ⟨b, fun _ hy p => hn _ (fun _ hj => hy _ (hb _ hj)) (p i k)⟩

theorem combined_read {A : ℕ → Family} {x : Bits} (h : combined A x) {i : ℕ}
    (v : ∀ k, (A i).viable k = true) : (A i).Legal (rowBits x i) := by
  have k := h i
  rwa [(A i).unchanged ((A i).legal_iff.mpr v)] at k
end SecondPath

#print axioms SecondPath.Nested.earlier
#print axioms SecondPath.intersection
#print axioms SecondPath.Family.keeps
#print axioms SecondPath.Family.decreases
#print axioms SecondPath.Family.closed_freeze
#print axioms SecondPath.Family.inhabited_freeze
#print axioms SecondPath.Family.nonempty
#print axioms SecondPath.Family.unchanged
#print axioms SecondPath.Family.legal_iff
#print axioms SecondPath.combined_has
#print axioms SecondPath.combined_closed
#print axioms SecondPath.combined_read
