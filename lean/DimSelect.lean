import DimOrder

/-!
# Exact retention by successive deletions

The test at any stage is only whether one more omitted word preserves
a specified lower bound on *all* finite cuts. It does not involve any
test for equality of two noncomputable real numbers.
-/
noncomputable section
namespace SecondPath

def omitWord (T : Tree) (s : Word) : Tree := fun t => T t ∧ t ≠ s

open Classical in
def step (w : Weight) (c : ℝ) (T : Tree) (s : Word) : Tree :=
  if Bound (omitWord T s) w [] c then omitWord T s else T

def stage (T : Tree) (w : Weight) (c : ℝ) (e : ℕ → Word) : ℕ → Tree
  | 0 => T
  | n+1 => step w c (stage T w c e n) (e n)

def exactTree (T : Tree) (w : Weight) (c : ℝ) (e : ℕ → Word) :=
  Inter (stage T w c e)

variable {T S : Tree} {w : Weight} {c : ℝ} {e : ℕ → Word}

theorem step_sub (s : Word) : Below (step w c T s) T := by
  unfold step
  split
  · exact fun _ h => h.1
  · exact fun _ h => h

theorem stage_sub (i j : ℕ) (h : i ≤ j) :
    Below (stage T w c e j) (stage T w c e i) := by
  induction j, h using Nat.le_induction with
  | base => exact fun _ k => k
  | succ j _ ih => exact fun t ht => ih t (step_sub _ t ht)

theorem stage_good (h : Bound T w [] c) (n : ℕ) :
    Bound (stage T w c e n) w [] c := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [stage, step]
    split
    · assumption
    · exact ih

theorem exact_good (h : Bound T w [] c) : Bound (exactTree T w c e) w [] c :=
  closed_bound _ stage_sub (stage_good h)

/-- The final membership answer for e n is settled at stage n+1. -/
theorem settle (h : Bound T w [] c) (n : ℕ) :
    exactTree T w c e (e n) ↔ stage T w c e (n+1) (e n) := by
  refine ⟨fun k => k (n+1), ?_⟩
  intro k
  by_contra hn
  have g : Bound (omitWord (stage T w c e n) (e n)) w [] c :=
    (exact_good (e := e) h).mono (fun s hs =>
      ⟨hs n, fun he => hn (he ▸ hs)⟩)
  rw [stage, step, if_pos g] at k
  exact k.2 rfl

theorem indispensable (he : Function.Surjective e)
    (inc : Below S (exactTree T w c e)) (hs : Bound S w [] c) :
    Below (exactTree T w c e) S := by
  intro s k
  obtain ⟨n,rfl⟩ := he s
  by_contra hn
  have g : Bound (omitWord (stage T w c e n) (e n)) w [] c :=
    hs.mono (fun t ht => ⟨inc t ht n, fun h => hn (h ▸ ht)⟩)
  have hh := k (n+1)
  rw [stage, step, if_pos g] at hh
  exact hh.2 rfl

theorem exact_support (he : Function.Surjective e)
    {g : Weight} (hf : Feasible (exactTree T w c e) w g) (hh : g [] = c) :
    exactTree T w c e = Pos g := by
  have k : Bound (Pos g) w [] c := by
    rw [← hh]
    exact (hf.restrict (fun _ h => h)).pay _
  have m := indispensable he hf.positive k
  exact funext fun t => propext ⟨m _, hf.positive t⟩

theorem retain (hw : ∀ s, 0 ≤ w s) (hv : GoesToZero w)
    (hp : 0 < c) (h : Bound T w [] c) (he : Function.Surjective e) :
    Perfect (exactTree T w c e) ∧ Below (exactTree T w c e) T ∧
      Bound (exactTree T w c e) w [] c := by
  have g := exact_good (e := e) h
  refine ⟨?_, fun _ k => k 0, g⟩
  obtain ⟨f, hf, hh⟩ := (cut_flow hw hp.le).mp g
  rw [exact_support he hf hh]
  exact hf.perfect hv (hh.symm ▸ hp)
end SecondPath

#print axioms SecondPath.step_sub
#print axioms SecondPath.stage_sub
#print axioms SecondPath.stage_good
#print axioms SecondPath.exact_good
#print axioms SecondPath.settle
#print axioms SecondPath.indispensable
#print axioms SecondPath.exact_support
#print axioms SecondPath.retain
