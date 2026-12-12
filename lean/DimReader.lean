import DimDecision

/-!
# A finite transcript reading finiteness of every input row

Walk and hit mention only the output tree. In a yes case the machine
searches for a unary terminator. Its search terminates, and even if
one allows any successful search result, the answers are forced.
-/
namespace SecondPath.Protocol
variable {x : Input} {s : Word} {S : Tree}
variable {i j k n : ℕ} {L : List ℕ}

def askYes (s : Word) := digit (digit s true) true
def hit (S : Tree) (s : Word) (j : ℕ) := S (digit (wait s j) true)
inductive Walk (S : Tree) : ℕ → Word → Prop
  | base : Walk S 0 []
  | no {i s} : Walk S i s → ¬ S (askYes s) → Walk S (i+1) (digit (digit s true) false)
  | yes {i s j} : Walk S i s → S (askYes s) → hit S (askYes s) j →
      Walk S (i+1) (digit (wait (askYes s) j) true)

theorem genuine (p : atPhase s (.yes i L 0)) (inc : Below S (coding x)) (a : hit S s j) :
    Cert x i j := by
  have e := wait_yes p j
  exact yes_gate.mp ((active_legal e.1 trivial).mp (clear_bit.mp (inc _ a))).2.2

theorem read_cert (p : atPhase s (.yes i L 0)) (inc : Below S (coding x)) (ps : Perfect S)
    (b : Big S s) (h : Cert x i k) :
    Big S (digit (wait s k) true) := by
  have steps : ∀ j ≤ k, Big S (wait s j) := by
    intro j
    induction j with
    | zero => exact fun _ => b
    | succ j ih =>
      intro he
      have v := ih (by omega)
      obtain ⟨u,hu⟩ := v.digit (wait_yes p j) trivial (by intro a;cases a <;> trivial) inc ps.down
      cases u
      · exact hu
      have := (genuine p inc (j := j) (hu.mem ps.down)).unique h
      omega
  obtain ⟨u,hu⟩ := (steps k le_rfl).digit (wait_yes p k) trivial
    (by intro a;cases a <;> trivial) inc ps.down
  cases u
  · have e : atPhase (digit (wait s k) false) (.yes i L (k+1)) :=
      (wait_yes p k).advance false
    exact (no_yes e.1 (fun j hj r => by have := r.unique h;omega) inc ps (hu.mem ps.down)).elim
  · exact hu

theorem Walk.correct (h : Walk S n s) (inc : Below S (coding x))
    (ps : Perfect S) (r : Rich S) :
    (∃ L, atPhase s (.ask n L)) ∧ Big S s := by
  induction h with
  | base => exact ⟨⟨[],rfl,rfl⟩,big_root inc ps.down r⟩
  | @no i s _ miss ih =>
    obtain ⟨⟨L,p⟩,b⟩ := ih
    have a : atPhase (digit s true) (.answer i L) := p.advance true
    have v := verdict a inc ps (enter p inc ps.down b)
    exact ⟨⟨i :: L,a.advance false⟩,
      v.2 false (iff_of_false Bool.false_ne_true (fun g => miss (v.1.mpr g)))⟩
  | @yes i s j _ g t ih =>
    obtain ⟨⟨L,p⟩,b⟩ := ih
    have a : atPhase (digit s true) (.answer i L) := p.advance true
    have y : atPhase (askYes s) (.yes i L 0) := a.advance true
    have v := verdict a inc ps (enter p inc ps.down b)
    have e := v.2 true (iff_of_true rfl (v.1.mp g))
    exact ⟨⟨L,(wait_yes y j).advance true⟩,read_cert y inc ps e (genuine y inc t)⟩

theorem Walk.reads (h : Walk S n s) (inc : Below S (coding x))
    (ps : Perfect S) (r : Rich S) :
    (S (askYes s) ↔ FiniteRow x n) ∧
    (S (askYes s) → ∃ j, hit S (askYes s) j ∧ ∀ k, hit S (askYes s) k → k=j) := by
  obtain ⟨⟨L,p⟩,b⟩ := h.correct inc ps r
  have a : atPhase (digit s true) (.answer n L) := p.advance true
  have y : atPhase (askYes s) (.yes n L 0) := a.advance true
  have v := verdict a inc ps (enter p inc ps.down b)
  refine ⟨v.1,?_⟩
  intro g
  have e := v.2 true (iff_of_true rfl (v.1.mp g))
  obtain ⟨j,c⟩ := certified (v.1.mp g)
  exact ⟨j,(read_cert y inc ps e c).mem ps.down,fun _ q => (genuine y inc q).unique c⟩

theorem walk_exists (inc : Below S (coding x)) (ps : Perfect S) (r : Rich S) (n : ℕ) :
    ∃ s, Walk S n s := by
  induction n with
  | zero => exact ⟨[],.base⟩
  | succ n ih =>
    obtain ⟨s,h⟩ := ih
    by_cases a : S (askYes s)
    · obtain ⟨j,hj,_⟩ := (h.reads inc ps r).2 a
      exact ⟨_,.yes h a hj⟩
    exact ⟨_,.no h a⟩

end SecondPath.Protocol

#print axioms SecondPath.Protocol.genuine
#print axioms SecondPath.Protocol.read_cert
#print axioms SecondPath.Protocol.Walk.correct
#print axioms SecondPath.Protocol.Walk.reads
#print axioms SecondPath.Protocol.walk_exists
