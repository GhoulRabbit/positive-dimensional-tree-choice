import DimStream

/-!
# The parallel search on two input paths

The search is finite at each stage, and any successful stage gives
both components of the output. No path need be identified as the
marked path before starting the search.
-/
namespace SecondPath
abbrev Allowed := ℕ → Prop
def Columns (E : Allowed) (L : Body) : Body :=
  fun x => ∀ k, First x k → E k.unpair.1 ∧ L (after k x)

variable {E : Allowed} {L : Body} {x y : Bits} {k n j : ℕ}

theorem marked (E : Allowed) (L : Body) : Columns E L zeros :=
  fun _ h => (Bool.false_ne_true h.1).elim

theorem valid_column (h : E n) (a : L x) (j : ℕ) :
    Columns E L (column (Nat.pair n j) x) := by
  intro k hk
  have p := hk.unique (first_column _ _)
  simpa only [p, Nat.unpair_pair, tail_column] using And.intro h a

theorem closed_columns (E : Allowed) (hc : Closed L) : Closed (Columns E L) := by
  intro x hx
  obtain ⟨k, hk⟩ := not_forall.mp hx
  have ha := (_root_.not_imp.mp hk).1
  have hb := (_root_.not_imp.mp hk).2
  by_cases h : E k.unpair.1
  · obtain ⟨m, hm⟩ := hc (after k x) (fun a => hb ⟨h, a⟩)
    exact ⟨k+1+m, fun y hy h' => hm _ hy.tail (h' k (ha.transfer (hy.cut (by omega)))).2⟩
  · exact ⟨k+1, fun y hy h' => h (h' k (ha.transfer hy)).1⟩

def scan (x y : Bits) : ℕ → Option (Bool × ℕ)
  | 0 => none
  | n+1 => match scan x y n with
    | some z => some z
    | none => if x n then some (false,n) else if y n then some (true,n) else none

def side (x y : Bits) (b : Bool) := if b then y else x

theorem no_hit : scan x y n = none ↔ Same x zeros n ∧ Same y zeros n := by
  induction n with
  | zero => exact ⟨fun _ => ⟨fun i hi => by omega, fun i hi => by omega⟩, fun _ => rfl⟩
  | succ n ih =>
    constructor
    · intro h
      simp only [scan] at h
      cases e : scan x y n with
      | some z => simp [e] at h
      | none =>
        obtain ⟨u, v⟩ := ih.mp e
        rw [e] at h
        have xx : x n = false := Bool.eq_false_iff.mpr (fun ht => by simp [ht] at h)
        have yy : y n = false := Bool.eq_false_iff.mpr (fun ht => by simp [xx,ht] at h)
        constructor
        · intro i hi
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with p | rfl
          · exact u i p
          · exact xx
        · intro i hi
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with p | rfl
          · exact v i p
          · exact yy
    · rintro ⟨u,v⟩
      have xx : x n = false := u n (by omega)
      have yy : y n = false := v n (by omega)
      simp [scan, ih.mpr ⟨u.cut (by omega), v.cut (by omega)⟩, xx, yy]

theorem scan_hit {b : Bool} (h : scan x y n = some (b,k)) :
    k < n ∧ First (side x y b) k := by
  induction n with
  | zero => simp [scan] at h
  | succ n ih =>
    rw [scan] at h
    cases e : scan x y n with
    | some z =>
      rw [e] at h
      obtain rfl : z = (b,k) := Option.some.inj h
      exact ⟨(ih e).1.trans (Nat.lt_succ_self _), (ih e).2⟩
    | none =>
      obtain ⟨u,v⟩ := no_hit.mp e
      rw [e] at h
      by_cases px : x n = true
      · simp [px] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨Nat.lt_succ_self _, px, u⟩
      · by_cases py : y n = true
        · simp [px,py] at h
          obtain ⟨rfl,rfl⟩ := h
          exact ⟨Nat.lt_succ_self _, py, v⟩
        · simp [px,py] at h

theorem scan_stable {b : Bool} (h : scan x y n = some (b,k)) :
    ∀ m ≥ n, scan x y m = some (b,k) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => simp [scan, ih]

theorem terminates (h : x ≠ y) : ∃ n b k, scan x y n = some (b,k) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  cases e : scan x y (i+1) with
  | some z => exact ⟨i+1, z.1, z.2, e⟩
  | none =>
    obtain ⟨u,v⟩ := no_hit.mp e
    exact (hi ((u.trans v.symm) i (by omega))).elim

theorem decode (hx : Columns E L x) (hy : Columns E L y)
    {b : Bool} (h : scan x y n = some (b,k)) :
    E k.unpair.1 ∧ L (after k (side x y b)) := by
  have ha : Columns E L (side x y b) := by cases b <;> assumption
  exact ha k (scan_hit h).2
end SecondPath

#print axioms SecondPath.marked
#print axioms SecondPath.valid_column
#print axioms SecondPath.closed_columns
#print axioms SecondPath.no_hit
#print axioms SecondPath.scan_hit
#print axioms SecondPath.scan_stable
#print axioms SecondPath.terminates
#print axioms SecondPath.decode
