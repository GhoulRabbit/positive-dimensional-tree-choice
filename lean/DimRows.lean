import DimForcing

/-!
# Retaining the unknown optimum codes simultaneous existential-universal tests

The first slot always has mass one half. Each other slot contains
a spine of possible witnesses. Failure leaves only one infinite path,
even when the failures are discovered at arbitrarily late stages.
-/
namespace SecondPath.Machine

variable {M : Machine} {s : Word} {i j : ℕ} {S : Tree}

def check (M : Machine) (s : Word) (t : ℕ) : Bool :=
  match (M.run s).1 with
  | .out => false
  | .test u v => M.entry u v t
  | _ => true

theorem negative (M : Machine) (s : Word) : M.tree s ↔ ∀ t, M.check s t = true := by
  unfold tree check
  cases (M.run s).1 <;> simp [permitted]

theorem row_pos (h : M.At s (.row i j)) {n : ℕ} (ok : ∀ t, M.entry i (j+n) t = true) :
    0 < V M.tree s := by
  induction n generalizing s j with
  | zero =>
    have ht : M.At (pair s false true) (.test i j) := h.next _ _
    rw [(h.two trivial (fun _ => rfl)).1, ht.test ok]
    exact add_pos_of_nonneg_of_pos (V_nn _ _) (half_pos _)
  | succ n ih =>
    have ht : M.At (pair s false false) (.row i (j+1)) := h.next _ _
    have eq : j+1+n = j+n.succ := by omega
    have g := ih ht (by rw [eq]; exact ok)
    rw [(h.two trivial (fun _ => rfl)).1]
    exact add_pos_of_pos_of_nonneg g (V_nn _ _)

theorem row_miss (h : M.At s (.row i j)) (miss : ¬ ∃ m, ∀ t, M.entry i m t = true)
    (inc : Below S M.tree) (ps : Perfect S) : ¬ S s := by
  apply alone (fun q => ∃ k, q = .row i k) _ ⟨j,rfl⟩ h inc ps
  rintro _ ⟨k,rfl⟩ a b hk
  cases a <;> cases b
  · exact ⟨rfl,rfl,k+1,rfl⟩
  · exact (miss ⟨k,hk⟩).elim
  · exact False.elim hk
  · exact False.elim hk

abbrev Table := ℕ → ℕ → ℕ → Bool

def rows (r : Table) : Machine :=
  ⟨fun n => match n with
    | 0 => .full
    | i+1 => .row i 0, fun _ _ => false, r⟩

theorem baseline (r : Table) : 1 / 2 ≤ V (rows r).tree [] := by
  have g : (rows r).At (slot 0) .full := (rows r).slot_at 0
  have h := ((rows r).spine_sum 0).1
  rw [g.full] at h
  change 1 / 2 ≤ V (rows r).tree (bar 0)
  rw [h]
  have t : half (slot 0) = 1 / 2 := by
    change half (pair [] false true) = _
    rw [half_pair,half_root]
  rw [t]
  exact le_add_of_nonneg_left (V_nn _ _)

theorem optimal_reads (r : Table) (ps : Perfect S) (inc : Below S (rows r).tree)
    (h : V S [] = V (rows r).tree []) (i : ℕ) :
    S (slot (i+1)) ↔ ∃ j, ∀ t, r i j t = true := by
  have start : (rows r).At (slot (i+1)) (.row i 0) := (rows r).slot_at _
  constructor
  · intro g
    by_contra k
    exact row_miss start k inc ps g
  · rintro ⟨j,hj⟩
    apply V_pos_mem
    rw [(reaches inc h (i+1)).2]
    apply row_pos start (n := j)
    rw [zero_add]
    exact hj

theorem optimal_instance (r : Table) :
    Down (rows r).tree ∧ (∀ s, (rows r).tree s ↔ ∀ t, (rows r).check s t = true) ∧
    1 / 2 ≤ V (rows r).tree [] ∧
    (∃ U, Perfect U ∧ Below U (rows r).tree ∧ V U [] = V (rows r).tree []) ∧
    (∀ U, Perfect U → Below U (rows r).tree → V U [] = V (rows r).tree [] →
      ∀ i, U (slot (i+1)) ↔ ∃ j, ∀ t, r i j t = true) := by
  have p : 0 < V (rows r).tree [] := lt_of_lt_of_le (by norm_num) (baseline r)
  exact ⟨(rows r).down, (rows r).negative, baseline r,
    ⟨_, maximum half_pos half_vanish (rows r).down p⟩,
    fun _ ps inc h => optimal_reads r ps inc h⟩
end SecondPath.Machine

#print axioms SecondPath.Machine.negative
#print axioms SecondPath.Machine.row_pos
#print axioms SecondPath.Machine.row_miss
#print axioms SecondPath.Machine.baseline
#print axioms SecondPath.Machine.optimal_reads
#print axioms SecondPath.Machine.optimal_instance
