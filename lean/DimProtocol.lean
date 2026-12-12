import DimRates
import DimReverse

/-!
# A closed protocol for coding finiteness by full dimension

For each row there are two possible answers. An affirmative answer
has a unique certificate, the position just after the last one, or
zero for an empty row. A negative answer is tested to increasing
precision at the exits. A suspended unary code gives only one path.
-/
namespace SecondPath.Protocol

abbrev Input := ℕ → ℕ → Bool
def Gone (x : Input) (i k : ℕ) : Prop := ∀ t, k ≤ t → x i t = false
def FiniteRow (x : Input) (i : ℕ) : Prop := ∃ k, Gone x i k
def Cert (x : Input) (i k : ℕ) : Prop :=
  (k = 0 ∨ x i (k-1) = true) ∧ Gone x i k

variable {x : Input} {i j k m n : ℕ}

theorem certified (h : FiniteRow x i) : ∃ k, Cert x i k := by
  classical
  have a : ∃ k, Gone x i k := h
  refine ⟨Nat.find a, ?_,Nat.find_spec a⟩
  by_cases e : Nat.find a = 0
  · exact Or.inl e
  right
  by_contra! no
  have g : Gone x i (Nat.find a - 1) := by
    intro t ht
    by_cases p : t = Nat.find a - 1
    · rw [p]
      simpa using no
    exact Nat.find_spec a _ (by omega)
  have := Nat.find_min' a g
  omega

theorem Cert.le (h : Cert x i j) (g : Gone x i k) : j ≤ k := by
  by_contra! e
  have b := h.1.resolve_left (by omega)
  rw [g _ (by omega)] at b
  contradiction

theorem Cert.unique (h : Cert x i j) (g : Cert x i k) : j = k :=
  le_antisymm (h.le g.2) (g.le h.2)

def late (x : Input) (i n k : ℕ) : Bool := decide (∃ t ≤ k, n ≤ t ∧ x i t = true)
def clears (x : Input) (L : List ℕ) (n k : ℕ) : Bool := L.all (fun i => late x i n k)

theorem cleared {L : List ℕ} (h : clears x L n k = true) (g : i ∈ L) :
    ∃ t ≤ k, n ≤ t ∧ x i t = true := by
  simp only [clears,List.all_eq_true,late,decide_eq_true_eq] at h
  exact h i g

theorem clearable {L : List ℕ} (h : ∀ i ∈ L, ¬ FiniteRow x i) (n : ℕ) :
    ∃ k, clears x L n k = true := by
  simp only [clears,List.all_eq_true,late,decide_eq_true_eq]
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons i L ih =>
    obtain ⟨k,hk⟩ := ih (fun j hj => h j (by simp [hj]))
    have b : ¬ Gone x i n := fun g => h i (by simp) ⟨n,g⟩
    unfold Gone at b
    push_neg at b
    obtain ⟨t,ht,he⟩ := b
    refine ⟨max t k,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨t,le_max_left _ _,ht,by simpa using he⟩
    obtain ⟨s,hs,f,g⟩ := hk j hj
    exact ⟨s,le_trans hs (le_max_right _ _),f,g⟩

inductive Phase
  | ask (n : ℕ) (L : List ℕ)
  | answer (n : ℕ) (L : List ℕ)
  | yes (n : ℕ) (L : List ℕ) (j : ℕ)
  | leave (n : ℕ) (L : List ℕ) (j : ℕ)
  | paid (n : ℕ)

def step : Phase → Bool → Phase
  | .ask n L, false => .leave n L 0
  | .ask n L, true => .answer n L
  | .answer n L, false => .ask (n+1) (n :: L)
  | .answer n L, true => .yes n L 0
  | .yes n L j, false => .yes n L (j+1)
  | .yes n L _, true => .ask (n+1) L
  | .leave n L j, false => .leave n L (j+1)
  | .leave n _ _, true => .paid n
  | .paid n, _ => .paid n

def period (n : ℕ) : ℕ := 2^(n+1)
def phase : Word → Phase
  | [] => .ask 0 []
  | b :: s => if 2 ∣ s.length + 1 then phase s else step (phase s) b

def gate (x : Input) (p : Phase) (t : ℕ) : Bool :=
  match p with
  | .yes i _ j => decide ((j = 0 ∨ x i (j-1) = true) ∧ (j ≤ t → x i t = false))
  | .leave n L j => clears x L n j
  | _ => true

def legal (x : Input) (s : Word) (t : ℕ) : Bool :=
  match phase s with
  | .paid n => decide (¬period n ∣ s.length + 1)
  | p => decide (¬2 ∣ s.length + 1) && gate x p t

def check (x : Input) (t : ℕ) : Word → Bool
  | [] => true
  | b :: s => check x t s && (!b || legal x s t)

def coding (x : Input) : Tree := fun s => ∀ t, check x t s = true

variable {s : Word} {p : Phase} {L : List ℕ}
theorem allowed : coding x (true :: s) ↔ coding x s ∧ ∀ t, legal x s t = true := by
  simp only [coding,check,Bool.not_true,Bool.false_or,Bool.and_eq_true,forall_and]

theorem clear_bit : coding x (false :: s) ↔ coding x s := by simp [coding,check]
theorem hereditary (x : Input) : Down (coding x) := by
  rintro (_|_) s h
  · exact clear_bit.mp h
  · exact (allowed.mp h).1

def Active : Phase → Prop
  | .paid _ => False
  | _ => True

theorem active_legal (h : phase s = p) (g : Active p) :
    coding x (true :: s) ↔ coding x s ∧ ¬2 ∣ s.length+1 ∧ ∀ t, gate x p t = true := by
  rw [allowed]
  cases p <;> simp [legal,h,forall_and,Active] at g ⊢

theorem yes_gate : (∀ t, gate x (.yes i L j) t = true) ↔ Cert x i j := by
  simp only [gate,Cert,Gone,decide_eq_true_eq,forall_and,forall_const]

theorem paid_legal (h : phase s = .paid n) :
    coding x (true :: s) ↔ coding x s ∧ ¬period n ∣ s.length+1 := by
  simp [allowed,legal,h]

theorem paid_forever (h : phase s = .paid n) (b : Bool) : phase (b :: s) = .paid n := by
  simp [phase,h,step]

theorem phase_change (h : phase s = p) (e : even s) (b : Bool) :
    phase (b :: s) = step p b := by
  unfold even at e
  rw [phase, if_neg (by omega),h]

theorem phase_same (s : Word) (e : ¬ even s) (b : Bool) : phase (b :: s) = phase s := by
  unfold even at e
  rw [phase,if_pos (by omega)]
end SecondPath.Protocol

#print axioms SecondPath.Protocol.certified
#print axioms SecondPath.Protocol.Cert.le
#print axioms SecondPath.Protocol.Cert.unique
#print axioms SecondPath.Protocol.cleared
#print axioms SecondPath.Protocol.clearable
#print axioms SecondPath.Protocol.allowed
#print axioms SecondPath.Protocol.clear_bit
#print axioms SecondPath.Protocol.hereditary
#print axioms SecondPath.Protocol.active_legal
#print axioms SecondPath.Protocol.yes_gate
#print axioms SecondPath.Protocol.paid_legal
#print axioms SecondPath.Protocol.paid_forever
#print axioms SecondPath.Protocol.phase_change
#print axioms SecondPath.Protocol.phase_same
