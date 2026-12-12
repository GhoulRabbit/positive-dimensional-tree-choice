import DimCofinal

/-!
# How a perfect output with the same dimension answers a question

The only geometric hypothesis used after the root is that exits
with unbounded indices occur below the current finite word.
-/
namespace SecondPath.Protocol
variable {x : Input} {s t : Word} {S : Tree} {p : Phase}
variable {i j k n : ℕ} {L : List ℕ}

theorem Big.mem (h : Big S s) (hd : Down S) : S s := by
  obtain ⟨_,_,a,b,_⟩ := h 0
  exact hd.suffix a b

theorem Big.choose (h : Big S s) (a : Active (phase s)) :
    ∃ b, Big S (b :: s) := by
  by_contra! miss
  have bound (b : Bool) : ∃ k, ∀ t n, Above (b :: s) t → S t → phase t = .paid n → n < k := by
    have c := miss b
    unfold Big at c
    push_neg at c
    exact c
  obtain ⟨l,hl⟩ := bound false
  obtain ⟨r,hr⟩ := bound true
  obtain ⟨t,n,at',hs,z,d⟩ := h (l+r)
  have len : s.length < t.length := by
    obtain ⟨u,rfl⟩ := at'
    cases u with
    | nil =>
      change phase s = .paid n at z
      rw [z] at a
      exact False.elim a
    | cons => simp;omega
  obtain ⟨b,g⟩ := longer at' len
  cases b
  · have := hl _ _ g hs z
    omega
  · have := hr _ _ g hs z
    omega

theorem Big.digit (h : Big S s) (hp : atPhase s p) (a : Active p)
    (g : ∀ b, Active (step p b)) (inc : Below S (coding x)) (hd : Down S) :
    ∃ b, Big S (Protocol.digit s b) := by
  obtain ⟨b,hb⟩ := h.choose (hp.1.symm ▸ a : Active (phase s))
  have r := phase_change hp.1 hp.2 b
  obtain ⟨c,hc⟩ := hb.choose (r.symm ▸ g b : Active (phase (b :: s)))
  cases c
  · exact ⟨b,hc⟩
  · have z := ((active_legal r (g _)).mp (inc _ (hc.mem hd))).2.1
    have e := hp.2
    unfold even at e
    rw [List.length_cons] at z
    omega

theorem inherit_state (P : Phase → Prop) (h : P (phase s)) (inc : Below S (coding x))
    (hd : Down S) (transfer : ∀ p, P p → ∀ b, (b = true → ∀ t, gate x p t = true) →
      P (step p b)) (a : Above s t) (b : S t) : P (phase t) := by
  obtain ⟨l,rfl⟩ := a
  induction l with
  | nil => exact h
  | cons c l ih =>
    have u := ih (hd c _ b)
    rw [List.cons_append,phase]
    split
    · exact u
    apply transfer _ u
    intro eq
    subst c
    by_cases g : Active (phase (l ++ s))
    · exact ((active_legal rfl g).mp (inc _ b)).2.2
    cases e : phase (l ++ s) <;> simp [e,Active,gate] at g ⊢

theorem leave_small (p : phase s = .leave n L j) (inc : Below S (coding x)) (hd : Down S) :
    ¬ Big S s := by
  intro h
  let P : Phase → Prop := fun z => z = .paid n ∨ ∃ a, z = .leave n L a
  obtain ⟨t,m,a,b,c,d⟩ := h (n+1)
  have r := inherit_state P (Or.inr ⟨j,p⟩) inc hd (by
    rintro z (rfl|⟨k,rfl⟩) u _
    all_goals cases u <;> simp [P,step]) a b
  simp [P,c] at r
  omega

def tracks (i k : ℕ) : Phase → Prop
  | .ask _ L | .answer _ L | .yes _ L _ | .leave _ L _ => i ∈ L
  | .paid m => m < k

theorem short_denial (p : phase s = .ask n (i :: L)) (g : Gone x i k)
    (inc : Below S (coding x)) (hd : Down S) : ¬ Big S s := by
  intro h
  have keep (z : Phase) (hz : tracks i k z) (b : Bool)
      (v : b = true → ∀ t, gate x z t = true) : tracks i k (step z b) := by
    cases z <;> cases b <;> simp [step,tracks] at hz ⊢ <;> try exact hz
    · exact Or.inr hz
    · obtain ⟨t,_,hn,ht⟩ := cleared (v rfl 0) hz
      by_contra! bad
      rw [g _ (by omega)] at ht
      contradiction
  obtain ⟨t,m,a,b,c,d⟩ := h k
  have r := inherit_state (tracks i k) (by simp [p,tracks]) inc hd keep a b
  simp [c,tracks,not_lt_of_ge d] at r

theorem enter (p : atPhase s (.ask n L)) (inc : Below S (coding x)) (hd : Down S)
    (g : Big S s) : Big S (digit s true) := by
  obtain ⟨b,hb⟩ := g.digit p trivial (by intro b;cases b <;> trivial) inc hd
  cases b
  · exact (leave_small (n := n) (j := 0) (L := L) (p.advance false).1 inc hd hb).elim
  · exact hb

theorem no_yes (p : phase s = .yes i L j) (miss : ∀ k ≥ j, ¬ Cert x i k)
    (inc : Below S (coding x)) (ps : Perfect S) : ¬ S s := by
  intro mem
  let P : Phase → Prop := fun z => ∃ k ≥ j, z = .yes i L k
  have keep (z : Phase) (hz : P z) (b : Bool)
      (v : b = true → ∀ t, gate x z t = true) : P (step z b) := by
    obtain ⟨k,e,rfl⟩ := hz
    cases b
    · exact ⟨k+1,by omega,rfl⟩
    · exact (miss _ e (yes_gate.mp (v rfl))).elim
  obtain ⟨t,a,_,b⟩ := ps.forks _ mem
  obtain ⟨k,e,v⟩ := inherit_state P ⟨_,le_rfl,p⟩ inc ps.down keep a (ps.down _ _ b)
  exact miss _ e (yes_gate.mp ((active_legal v trivial).mp (inc _ b)).2.2)

theorem verdict (p : atPhase s (.answer i L)) (inc : Below S (coding x)) (ps : Perfect S)
    (g : Big S s) : (S (digit s true) ↔ FiniteRow x i) ∧
    (∀ b, (b = true ↔ FiniteRow x i) → Big S (digit s b)) := by
  have y : atPhase (digit s true) (.yes i L 0) := p.advance true
  have z : atPhase (digit s false) (.ask (i+1) (i :: L)) := p.advance false
  obtain ⟨b,hb⟩ := g.digit p trivial (by intro b;cases b <;> trivial) inc ps.down
  by_cases f : FiniteRow x i
  · obtain ⟨k,hk⟩ := certified f
    have yes : b = true := by
      cases b
      · exact (short_denial z.1 hk.2 inc ps.down hb).elim
      rfl
    subst b
    exact ⟨iff_of_true (hb.mem ps.down) f, fun c e => (e.mpr f).symm ▸ hb⟩
  have no := no_yes y.1 (fun k _ cert => f ⟨k,cert.2⟩) inc ps
  cases b
  · refine ⟨iff_of_false no f,?_⟩
    rintro (_|_) e
    · exact hb
    exact (f (e.mp rfl)).elim
  exact (no (hb.mem ps.down)).elim

end SecondPath.Protocol

#print axioms SecondPath.Protocol.Big.mem
#print axioms SecondPath.Protocol.Big.choose
#print axioms SecondPath.Protocol.Big.digit
#print axioms SecondPath.Protocol.inherit_state
#print axioms SecondPath.Protocol.leave_small
#print axioms SecondPath.Protocol.short_denial
#print axioms SecondPath.Protocol.enter
#print axioms SecondPath.Protocol.no_yes
#print axioms SecondPath.Protocol.verdict
