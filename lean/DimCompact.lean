import DimStream

/-!
# Why compact choice cannot supply the missing integer

We use only the closed graph of legal answers and finite observation
of an integer-valued postprocessor at legal pairs. A convergent family
of valid names forces any proposed answers to escape every bound.
-/
noncomputable section
namespace SecondPath

def Often (P : ℕ → Prop) := ∀ n, ∃ i, n ≤ i ∧ P i
def Cluster (f : ℕ → Bits) (x : Bits) := ∀ n, Often (fun i => Same x (f i) n)

theorem refine_bit {P : ℕ → Prop} (h : Often P) (g : ℕ → Bool) :
    ∃ b, Often (fun i => P i ∧ b = g i) := by
  by_cases k : Often (fun i => P i ∧ false = g i)
  · exact ⟨false,k⟩
  obtain ⟨m,hm⟩ := not_forall.mp k
  refine ⟨true,?_⟩
  intro n
  obtain ⟨i,hi,pi⟩ := h (m+n)
  exact ⟨i,by omega,pi,by
    cases e : g i with
    | false => exact False.elim (hm ⟨i,by omega,pi,e.symm⟩)
    | true => rfl⟩

abbrev Frequent := {P : ℕ → Prop // Often P}

def takeBit (f : ℕ → Bits) (n : ℕ) (A : Frequent) : Bool :=
  (refine_bit A.2 (fun i => f i n)).choose

def refineAt (f : ℕ → Bits) (n : ℕ) (A : Frequent) : Frequent :=
  ⟨fun i => A.1 i ∧ takeBit f n A = f i n,(refine_bit A.2 (fun i => f i n)).choose_spec⟩

def layers (f : ℕ → Bits) : ℕ → Frequent
  | 0 => ⟨fun _ => True, fun i => ⟨i,le_rfl,trivial⟩⟩
  | n+1 => refineAt f n (layers f n)

def clusterPoint (f : ℕ → Bits) : Bits := fun n => takeBit f n (layers f n)

theorem clusters (f : ℕ → Bits) : Cluster f (clusterPoint f) := by
  have g (n j : ℕ) : (layers f n).1 j → Same (clusterPoint f) (f j) n := by
    induction n with
    | zero => exact fun _ i hi => by omega
    | succ n ih =>
      intro a i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with p | rfl
      · exact ih a.1 _ p
      · exact a.2
  intro n m
  obtain ⟨j,le,h⟩ := (layers f n).2 m
  exact ⟨j,le,g n j h⟩

abbrev Name := ℕ → Option ℕ
def Keeps (p : Name) (k : ℕ) := ∀ i, p i ≠ some k
def Compatible (p q : Name) (n : ℕ) := ∀ i < n, p i = q i
def blank : Name := fun _ => none
def late (n : ℕ) : Name :=
  fun i => if i < n then none else if i-n ≤ n then some (i-n) else none

theorem late_valid (n : ℕ) : Keeps (late n) (n+1) := by
  intro i
  unfold late
  split
  · simp
  split
  · simp only [ne_eq,Option.some.injEq]
    omega
  simp

theorem late_large {n k : ℕ} (h : Keeps (late n) k) : n < k := by
  by_contra! e
  exact h (n+k) (by simp [late,e])

theorem late_same (m n : ℕ) (e : m ≤ n) : Compatible blank (late n) m :=
  fun _ hi => (if_pos (hi.trans_le e)).symm

structure Strategy where
  legal : Name → Body
  answer : Name → Bits → ℕ
  total : ∀ p, (∃ k, Keeps p k) → ∃ x, legal p x
  closed : ∀ p x, (∃ k, Keeps p k) → ¬legal p x →
    ∃ n, ∀ q y, (∃ k, Keeps q k) → Compatible p q n → Same x y n → ¬legal q y
  discrete : ∀ p x, (∃ k, Keeps p k) → legal p x →
    ∃ n, ∀ q y, (∃ k, Keeps q k) → Compatible p q n → Same x y n →
      legal q y → answer p x = answer q y
  correct : ∀ p x, (∃ k, Keeps p k) → legal p x → Keeps p (answer p x)

theorem no_compact_strategy (A : Strategy) : False := by
  have h (i : ℕ) : ∃ k, Keeps (late i) k := ⟨_,late_valid i⟩
  let f (i : ℕ) := (A.total _ (h i)).choose
  have hf (i : ℕ) : A.legal (late i) (f i) := (A.total _ (h i)).choose_spec
  let x := clusterPoint f
  have b : ∃ k, Keeps blank k := ⟨0,fun _ => by simp [blank]⟩
  have g : A.legal blank x := by
    by_contra q
    obtain ⟨n,hn⟩ := A.closed _ _ b q
    obtain ⟨i,hi,e⟩ := clusters f n n
    exact hn _ _ (h i) (late_same _ _ hi) e (hf i)
  obtain ⟨n,hn⟩ := A.discrete _ _ b g
  obtain ⟨i,hi,e⟩ := clusters f n (n + A.answer blank x)
  have k : n ≤ i := by omega
  have same : A.answer blank x = A.answer (late i) (f i) :=
    hn _ _ (h i) (late_same _ _ k) e (hf i)
  have lt := late_large (A.correct _ _ (h i) (hf i))
  omega
end SecondPath

#print axioms SecondPath.refine_bit
#print axioms SecondPath.clusters
#print axioms SecondPath.late_valid
#print axioms SecondPath.late_large
#print axioms SecondPath.late_same
#print axioms SecondPath.no_compact_strategy
