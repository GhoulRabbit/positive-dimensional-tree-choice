import DimProtocol
import DimLocal

/-!
# High exits and arbitrarily large exponents

Below an exit exactly every d-th coordinate is pinned. Conversely
a tree omitting the high exits must pin every bit at a common period,
including the bits on unfinished codes.
-/
namespace SecondPath.Protocol

variable {x : Input} {s : Word} {n i j k : ℕ} {L : List ℕ} {p : Phase}
variable {S : Tree}

def atPhase (s : Word) (p : Phase) : Prop := phase s = p ∧ even s
def digit (s : Word) (b : Bool) : Word := false :: b :: s

theorem atPhase.advance (h : atPhase s p) (b : Bool) : atPhase (digit s b) (step p b) := by
  have e := h.2
  unfold even at e
  refine ⟨?_,by simp [even,digit];omega⟩
  exact (phase_same (b :: s) (by simp [even];omega) false).trans (phase_change h.1 h.2 b)

theorem atPhase.ok (h : atPhase s p) (a : Active p) (f : coding x s)
    (g : ∀ t, gate x p t = true) : coding x (digit s true) := by
  have e := h.2
  unfold even at e
  exact clear_bit.mpr ((active_legal h.1 a).mpr ⟨f,by omega,g⟩)

theorem zero_digit (h : coding x s) : coding x (digit s false) :=
  clear_bit.mpr (clear_bit.mpr h)

def wait (s : Word) : ℕ → Word
  | 0 => s
  | j+1 => digit (wait s j) false

theorem wait_ok (h : coding x s) (j : ℕ) : coding x (wait s j) := by
  induction j with
  | zero => exact h
  | succ j ih => exact zero_digit ih

theorem wait_yes (h : atPhase s (.yes i L 0)) (j : ℕ) :
    atPhase (wait s j) (.yes i L j) := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih.advance false

theorem wait_exit (h : atPhase s (.leave n L 0)) (j : ℕ) :
    atPhase (wait s j) (.leave n L j) := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih.advance false

theorem reach (x : Input) (n : ℕ) :
    ∃ s L, atPhase s (.ask n L) ∧ coding x s ∧ ∀ i ∈ L, ¬FiniteRow x i := by
  induction n with
  | zero => exact ⟨[],[],⟨rfl,rfl⟩,fun _ => rfl,by simp⟩
  | succ n ih =>
    obtain ⟨s,L,state,f,ng⟩ := ih
    have a : atPhase (digit s true) (.answer n L) := state.advance true
    have b : coding x (digit s true) := state.ok trivial f (fun _ => rfl)
    by_cases g : FiniteRow x n
    · obtain ⟨j,hj⟩ := certified g
      have d : atPhase (digit (digit s true) true) (.yes n L 0) := a.advance true
      have v := wait_yes d j
      exact ⟨_,L,v.advance true,
        v.ok trivial (wait_ok (a.ok trivial b (fun _ => rfl)) j) (yes_gate.mpr hj),ng⟩
    · refine ⟨_,n :: L,a.advance false,zero_digit b,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact g
      exact ng i hi

theorem exits (x : Input) (n : ℕ) : ∃ s, phase s = .paid n ∧ coding x s := by
  obtain ⟨s,L,h,f,g⟩ := reach x n
  obtain ⟨k,r⟩ := clearable g n
  have a : atPhase (digit s false) (.leave n L 0) := h.advance false
  have b := wait_exit a k
  exact ⟨_,(b.advance true).1,b.ok trivial (wait_ok (zero_digit f) k) (fun _ => r)⟩

theorem paid_bound (h : phase s = .paid n) (f : coding x s) :
    Bound (coding x) (exponent (period n)) s (exponent (period n) s) := by
  intro r cut
  induction cut with
  | stop s => exact le_rfl
  | empty s e => contradiction
  | @join s u v l r ihl ihr =>
    have a := ihl (paid_forever h _) (clear_bit.mpr f)
    by_cases z : period n ∣ s.length+1
    · rw [exp_pinned z] at a
      exact a.trans (le_add_of_nonneg_right (r.nn (exp_nn _)))
    have b := ihr (paid_forever h _) ((paid_legal h).mpr ⟨f,z⟩)
    rw [exp_free z] at a b
    simpa only [add_halves] using add_le_add a b

theorem rich_input (x : Input) : Rich (coding x) := by
  intro d hd
  obtain ⟨s,h,g⟩ := exits x d
  have k := live_root (hereditary x) (exp_pos (period d))
    ((exp_pos _ _).trans_le (le_value (paid_bound h g)))
  apply k.trans_le
  have le (t : Word) : exponent (period d) t ≤ exponent d t := by
    apply dyad_anti
    apply Nat.sub_le_sub_left
    have d' : d ≤ period d := le_trans (Nat.le_succ _) Nat.lt_two_pow_self.le
    exact Nat.div_le_div_left d' (by omega)
  apply le_value
  intro a c
  obtain ⟨_,b,f⟩ := raise_cost le c
  exact (value_le (exp_nn _) f).trans b

def Big (S : Tree) (s : Word) :=
  ∀ k, ∃ t n, Above s t ∧ S t ∧ phase t = .paid n ∧ k ≤ n

theorem big_root (inc : Below S (coding x)) (down : Down S) (g : Rich S) : Big S [] := by
  intro k
  obtain ⟨s,e,hs⟩ := rich_breaks g (period k) (by unfold period;positivity)
  have z : 2 ∣ s.length+1 := dvd_trans (show 2 ∣ period k from
    by simp [period,pow_succ]) e
  have pre := inc _ hs
  by_cases h : Active (phase s)
  · exact False.elim (((active_legal rfl h).mp pre).2.1 z)
  obtain ⟨n,hn⟩ : ∃ n, phase s = .paid n := by
    cases a : phase s <;> simp [a,Active] at h ⊢
  refine ⟨s,n,⟨s,by simp⟩,down _ _ hs,hn,?_⟩
  · by_contra! l
    have d : period n ∣ period k := Nat.pow_dvd_pow _ (by omega)
    exact ((paid_legal hn).mp pre).2 (dvd_trans d e)

end SecondPath.Protocol

#print axioms SecondPath.Protocol.atPhase.advance
#print axioms SecondPath.Protocol.atPhase.ok
#print axioms SecondPath.Protocol.zero_digit
#print axioms SecondPath.Protocol.wait_ok
#print axioms SecondPath.Protocol.wait_yes
#print axioms SecondPath.Protocol.wait_exit
#print axioms SecondPath.Protocol.reach
#print axioms SecondPath.Protocol.exits
#print axioms SecondPath.Protocol.paid_bound
#print axioms SecondPath.Protocol.rich_input
#print axioms SecondPath.Protocol.big_root
