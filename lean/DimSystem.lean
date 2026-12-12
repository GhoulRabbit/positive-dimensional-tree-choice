import DimHalf

/-!
# A binary tree that processes a stream of two-bit blocks

The names in State have a concrete meaning. A spine dispatches the
queries. The gate and wait states encode existential tests. The row
and test states encode an existential followed by a universal test.
-/
namespace SecondPath
inductive State
  | out
  | full
  | spine (i : ℕ)
  | gate (i : ℕ)
  | wait (i : ℕ) (tag : Bool) (j : ℕ)
  | row (i j : ℕ)
  | test (i j : ℕ)
  deriving DecidableEq

structure Machine where
  launch : ℕ → State
  event : ℕ → ℕ → Bool
  entry : ℕ → ℕ → ℕ → Bool

namespace Machine
variable (M : Machine)
def Free (q : State) (a : Bool) : State := if a then .out else q

def advance : State → Bool → Bool → State
  | .out, _, _ => .out
  | .full, a, _ => Free .full a
  | .spine i, a, b => Free (if b then M.launch i else .spine (i+1)) a
  | .gate i, a, _ => .wait i a 0
  | .wait i tag j, a, b =>
    Free (if M.event i j then (if tag then .full else .out)
          else if b then (if tag then .out else .full)
          else .wait i tag (j+1)) a
  | .row i j, a, b => Free (if b then .test i j else .row i (j+1)) a
  | .test i j, a, _ => Free (.test i j) a

def permitted : State → Prop
  | .out => False
  | .test i j => ∀ t, M.entry i j t = true
  | _ => True

def tick : State × Option Bool → Bool → State × Option Bool
  | (q,none), a => (q,some a)
  | (q,some a), b => (M.advance q a b,none)

def run : Word → State × Option Bool
  | [] => (.spine 0, none)
  | b :: t => M.tick (run t) b
def tree : Tree := fun s => M.permitted (M.run s).1

def At (s : Word) (q : State) := M.run s = (q,none)

variable {M} {s : Word} {q : State}
theorem At.even (h : M.At s q) : SecondPath.even s := by
  have hlen : ∀ t : Word, t.length % 2 = if (M.run t).2.isSome then 1 else 0 := by
    intro t
    induction t with
    | nil => rfl
    | cons b t ih =>
      obtain ⟨⟨r,f⟩,e⟩ : ∃ z, M.run t = z := ⟨_, rfl⟩
      rw [e] at ih
      rw [List.length_cons, run, e]
      cases f <;> simp [tick] at ih ⊢ <;> omega
  have g := hlen s
  rw [show M.run s = (q,none) from h] at g
  exact g

theorem At.next (h : M.At s q) (a b : Bool) : M.At (pair s a b) (M.advance q a b) := by
  unfold At at *
  simp [pair, run, h, tick]

theorem At.mem (h : M.At s q) : M.tree s ↔ M.permitted q := by
  unfold tree
  rw [show M.run s = (q,none) from h]

theorem At.zero (h : M.At s .out) : V M.tree s = 0 :=
  V_zero (fun k => h.mem.mp k)

theorem backward (M : Machine) (q : State) (a b : Bool) :
    M.permitted (M.advance q a b) → M.permitted q := by
  cases q <;> cases a <;> simp [advance, permitted, Free]

theorem down (M : Machine) : Down M.tree := by
  intro b s
  unfold tree
  rw [run]
  cases M.run s with
  | mk q f =>
    cases f with
    | none => exact fun h => h
    | some a => exact M.backward q a b

theorem At.sum (h : M.At s q) (hq : M.permitted q)
    (hu : total M.tree s ≤ half s) : V M.tree s = total M.tree s :=
  V_sum M.down h.even (h.mem.mpr hq) hu

/-- At a state that forces the first marker bit to be zero, no
truncation occurs. This is the local additivity used on both spines. -/
theorem At.two (h : M.At s q) (hq : M.permitted q)
    (h1 : ∀ b, M.advance q true b = .out) :
    V M.tree s = V M.tree (pair s false false) + V M.tree (pair s false true) ∧
      V M.tree s = total M.tree s := by
  have z (b) : V M.tree (pair s true b) = 0 := by
    have e := h.next true b
    rw [h1] at e
    exact e.zero
  have eq : total M.tree s = V M.tree (pair s false false) + V M.tree (pair s false true) := by
    simp [total,z]
  have k := add_le_add (V_cap M.tree (pair s false false))
    (V_cap M.tree (pair s false true))
  rw [half_pair, half_pair, add_halves] at k
  have sum := h.sum hq (eq.le.trans k)
  exact ⟨sum.trans eq, sum⟩

def bar : ℕ → Word
  | 0 => []
  | n+1 => pair (bar n) false false
def slot (n : ℕ) := pair (bar n) false true

theorem spine_at (M : Machine) (i : ℕ) : M.At (bar i) (.spine i) := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih.next false false

theorem slot_at (M : Machine) (i : ℕ) : M.At (slot i) (M.launch i) :=
  (M.spine_at i).next false true

theorem spine_sum (M : Machine) (i : ℕ) :
    V M.tree (bar i) = V M.tree (bar (i+1)) + V M.tree (slot i) ∧
    V M.tree (bar i) = total M.tree (bar i) :=
  (M.spine_at i).two trivial (fun _ => rfl)

theorem reaches {S : Tree} (inc : Below S M.tree)
    (h : V S [] = V M.tree []) (i : ℕ) :
    V S (bar i) = V M.tree (bar i) ∧ V S (slot i) = V M.tree (slot i) := by
  have k : V S (bar i) = V M.tree (bar i) := by
    induction i with
    | zero => exact h
    | succ n ih => exact keep_two inc ih (M.spine_sum n).2 false false
  exact ⟨k, keep_two inc k (M.spine_sum i).2 false true⟩
end Machine
end SecondPath

#print axioms SecondPath.Machine.At.even
#print axioms SecondPath.Machine.At.next
#print axioms SecondPath.Machine.At.mem
#print axioms SecondPath.Machine.At.zero
#print axioms SecondPath.Machine.backward
#print axioms SecondPath.Machine.down
#print axioms SecondPath.Machine.At.sum
#print axioms SecondPath.Machine.At.two
#print axioms SecondPath.Machine.spine_at
#print axioms SecondPath.Machine.slot_at
#print axioms SecondPath.Machine.spine_sum
#print axioms SecondPath.Machine.reaches
