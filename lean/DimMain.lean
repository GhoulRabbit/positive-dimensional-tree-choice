import DimDouble
import DimBranches
import DimExact
import DimFreeze
import DimOutput

/-!
# Main tree theorems

These are the concrete statements on binary words, capacities and
sequences. The interpretation in subsystems of arithmetic and the
Weihrauch classifications are given in the paper.
-/
namespace SecondPath

theorem charge_and_paths {T : Tree} {w : Weight} {c : ℝ}
    (hw : ∀ t, 0 ≤ w t) (hz : GoesToZero w) (h : Bound T w [] c)
    {a : ℚ} (ha : 0 < a) (hl : (a:ℝ) < c) :
    ∃ (U : Tree) (d : Word → ℚ) (f : ℕ → Bits), Perfect U ∧ Below U T ∧
      (∀ s, U s ↔ 0 < d s) ∧ d [] = a ∧
      Feasible U w (fun s => (d s : ℝ)) ∧ Bound U w [] a ∧
      (∀ i : ℕ, thru U (f i)) ∧ Function.Injective f := by
  obtain ⟨U,d,ps,inc,mem,root,good,bd⟩ := extract hw hz h ha hl
  obtain ⟨f,hf,p⟩ := ps.sequence
  exact ⟨U,d,f,ps,inc,mem,root,good,bd,hf,p⟩

theorem reversal (produce : ∀ U, Down U → Bound U half [] 1 → ∃ x, thru U x)
    {T : Tree} (hd : Down T) (h : Tall T) : ∃ y, thru T y := by
  obtain ⟨x,hx⟩ := produce _ (periodic_down hd) (periodic_bound hd h)
  exact ⟨takeEven x,periodic_path hx⟩

theorem marked_problem (p : Exclusions) (u : Word → Bool)
    (e : ∃ i, survives p i) (v : ∃ x, thru (fun s => u s = true) x) :
    let C : Body := fun x => ∀ k i, test p u x k i = true
    Closed C ∧ C zeros ∧ Perfect (stem C) ∧ NullBody C ∧ LocalFull C ∧
      (∀ x y, C x → C y → x ≠ y → ∃ n b k,
        (∀ m ≥ n, scan x y m = some (b,k)) ∧ survives p k.unpair.1 ∧
        thru (fun s => u s = true) (project (after k (side x y b)))) := by
  intro C
  let U : Tree := fun s => u s = true
  have eq : C = Columns (survives p) (Tail U) := by
    funext x
    apply propext
    change (∀ k i, test p u x k i = true) ↔ _
    simp only [test_spec]
    exact checks
  rw [eq]
  obtain ⟨hc,z,ps,nu,lc⟩ := lower_instance e v
  exact ⟨hc,z,ps,nu,lc,fun _ _ hx hy ne =>
    recover ((branch hc).mpr hx) ((branch hc).mpr hy) ne⟩

theorem supplied {T : Tree} {w : Weight} {c : ℝ}
    (hw : ∀ t, 0 ≤ w t) (hz : GoesToZero w) (hc : 0 < c) (h : Bound T w [] c)
    {enum : ℕ → Word} (he : Function.Surjective enum) :
    let U := exactTree T w c enum
    Perfect U ∧ Below U T ∧ Bound U w [] c ∧
      (∀ n, U (enum n) ↔ stage T w c enum (n+1) (enum n)) := by
  obtain ⟨p,b,d⟩ := retain hw hz hc h he
  exact ⟨p,b,d,settle h⟩

theorem optimum {T : Tree} {w : Weight} (hw : ∀ t, 0 < w t)
    (hz : GoesToZero w) (hd : Down T) (hp : 0 < value T w []) :
    Perfect (live T w) ∧ Below (live T w) T ∧
    value (live T w) w [] = value T w [] ∧
    (∀ s, live T w s ↔ ∃ q : ℚ, 0 < q ∧ Bound T w s q) := by
  obtain ⟨p,b,e⟩ := maximum hw hz hd hp
  exact ⟨p,b,e,fun _ => live_iff (fun _ => (hw _).le)⟩
end SecondPath

#print axioms SecondPath.charge_and_paths
#print axioms SecondPath.reversal
#print axioms SecondPath.marked_problem
#print axioms SecondPath.supplied
#print axioms SecondPath.optimum
