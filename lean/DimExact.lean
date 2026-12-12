import DimRows
import DimWait
import DimSelect

/-!
# Exact preservation of a supplied bound

All inputs in the lower construction are decidable relative to the
bit array. The bound is always one. A single membership query on
*any* legal output decides the corresponding existential test.
-/
namespace SecondPath.Machine

variable {M : Machine} {s : Word} {i : ℕ} {S : Tree}

theorem gate_total (h : M.At s (.gate i)) : total M.tree s = half s := by
  have mass (b) :
      V M.tree (pair s false b) + V M.tree (pair s true b) = half s/2 := by
    have a : M.At (pair s false b) (.wait i false 0) := h.next _ _
    have c : M.At (pair s true b) (.wait i true 0) := h.next _ _
    exact (wait_mass a c (by rw [half_pair,half_pair])).trans (half_pair _ _ _)
  unfold total
  linarith [mass false, mass true]

theorem gate_sat (h : M.At s (.gate i)) :
    V M.tree s = half s ∧ V M.tree s = total M.tree s := by
  have e := gate_total h
  have g := h.sum trivial e.le
  exact ⟨g.trans e,g⟩

abbrev Array2 := ℕ → ℕ → Bool
def events (x : Array2) : Machine := ⟨State.gate, x, fun _ _ _ => true⟩

def bitTree (x : Array2) (s : Word) : Bool := decide (((events x).run s).1 ≠ .out)

theorem bit_tree (x : Array2) (s : Word) : (events x).tree s ↔ bitTree x s = true := by
  unfold bitTree tree
  cases ((events x).run s).1 <;> simp [permitted,events]

theorem slot_sat (x : Array2) (i : ℕ) :
    V (events x).tree (slot i) = half (bar i) / 2 :=
  (gate_sat (i := i) ((events x).slot_at i)).1.trans (half_pair _ _ _)

theorem root_sat (x : Array2) : V (events x).tree [] = 1 := by
  have b : V (events x).tree [] ≤ 1 := (V_cap _ _).trans_eq half_root
  apply le_antisymm b
  by_contra! he
  have err (i : ℕ) :
      half (bar i) - V (events x).tree (bar i) = 1 - V (events x).tree [] := by
    induction i with
    | zero =>
      change half [] - _ = _
      rw [half_root]
      rfl
    | succ i ih =>
      have g := ((events x).spine_sum i).1
      rw [slot_sat] at g
      have h : half (bar (i+1)) = half (bar i)/2 := half_pair _ _ _
      linarith
  obtain ⟨n, hn⟩ := half_vanish _ (sub_pos.mpr he)
  have k (i : ℕ) : i ≤ (bar i).length := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      rw [bar,pair,List.length_cons,List.length_cons]
      omega
  exact (not_lt_of_ge ((err n).symm.le.trans (sub_le_self _ (V_nn _ _)))) (hn _ (k n))

def query (i : ℕ) : Word := pair (slot i) true false

theorem exact_reads (x : Array2) (ps : Perfect S) (inc : Below S (events x).tree)
    (h : Bound S half [] 1) (i : ℕ) :
    S (query i) ↔ ∃ j, x i j = true := by
  have hi : (events x).At (slot i) (.gate i) := (events x).slot_at _
  have ht : (events x).At (query i) (.wait i true 0) := hi.next _ _
  constructor
  · intro a
    by_contra k
    exact wait_miss ht k inc ps a
  · rintro ⟨j,hj⟩
    have eq : V S [] = V (events x).tree [] :=
      le_antisymm (value_mono half_nn inc _) ((root_sat x).le.trans (le_value h))
    have k : V S (query i) = V (events x).tree (query i) :=
      keep_two inc (reaches inc eq i).2 (gate_sat hi).2 true false
    apply V_pos_mem
    rw [k]
    apply wait_pos ht (n := j)
    rw [zero_add]
    exact hj

theorem exact_instance (x : Array2) :
    Down (events x).tree ∧ (∀ s, (events x).tree s ↔ bitTree x s = true) ∧
    Bound (events x).tree half [] 1 ∧
    (∃ U, Perfect U ∧ Below U (events x).tree ∧ Bound U half [] 1) ∧
    (∀ U, Perfect U → Below U (events x).tree → Bound U half [] 1 →
      ∀ i, U (query i) ↔ ∃ j, x i j = true) := by
  have hp : 0 < V (events x).tree [] := (root_sat x).symm ▸ (show (0:ℝ) < 1 by norm_num)
  obtain ⟨p,b,e⟩ := maximum half_pos half_vanish (events x).down hp
  have bd {T : Tree} (e : V T [] = 1) : Bound T half [] 1 :=
    fun _ h => e.symm.le.trans (value_le half_nn h)
  exact ⟨(events x).down, bit_tree x, bd (root_sat x), ⟨_,p,b,bd (e.trans (root_sat x))⟩,
    fun _ ps inc h => exact_reads x ps inc h⟩
end SecondPath.Machine

#print axioms SecondPath.Machine.gate_total
#print axioms SecondPath.Machine.gate_sat
#print axioms SecondPath.Machine.bit_tree
#print axioms SecondPath.Machine.slot_sat
#print axioms SecondPath.Machine.root_sat
#print axioms SecondPath.Machine.exact_reads
#print axioms SecondPath.Machine.exact_instance
