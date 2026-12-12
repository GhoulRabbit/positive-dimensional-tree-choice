import DimForcing

/-!
# A conserved transfer detected by a perfect subtree

An event at stage j transfers the residual capacity of the all-zero
continuation from tag 0 to tag 1. As long as there is no event, half
the residual capacity is paid out on the tag-0 side. An infinite wait
leaves a unique tag-1 path. The sum is exact, including in this case.
-/
namespace SecondPath.Machine

variable {M : Machine} {s t : Word} {i j : ℕ} {S : Tree}

theorem wait_yes (a : M.At s (.wait i false j)) (b : M.At t (.wait i true j))
    (e : M.event i j = true) : V M.tree s = 0 ∧ V M.tree t = half t := by
  have z (k) : M.At (pair s false k) .out := by
    simpa [advance,Free,e] using a.next false k
  have f (k) : M.At (pair t false k) .full := by
    simpa [advance,Free,e] using b.next false k
  rw [(a.two trivial (fun _ => rfl)).1, (b.two trivial (fun _ => rfl)).1,
      (z _).zero, (z _).zero, (f _).full, (f _).full, half_pair, half_pair, add_halves]
  exact ⟨zero_add _,rfl⟩

theorem wait_no (a : M.At s (.wait i false j)) (b : M.At t (.wait i true j))
    (e : M.event i j = false) :
    M.At (pair s false false) (.wait i false (j+1)) ∧
    M.At (pair t false false) (.wait i true (j+1)) ∧
    V M.tree s = V M.tree (pair s false false) + half s/2 ∧
    V M.tree t = V M.tree (pair t false false) := by
  have f : M.At (pair s false true) .full := by
    simpa [advance,Free,e] using a.next false true
  have z : M.At (pair t false true) .out := by
    simpa [advance,Free,e] using b.next false true
  refine ⟨by simpa [advance,Free,e] using a.next false false,
    by simpa [advance,Free,e] using b.next false false, ?_, ?_⟩
  · rw [(a.two trivial (fun _ => rfl)).1, f.full, half_pair]
  · rw [(b.two trivial (fun _ => rfl)).1, z.zero, add_zero]

/-- A nonzero discrepancy would survive down the zero spine while
the capacity tending to zero bounds it on both sides. -/
theorem wait_mass (a : M.At s (.wait i false j)) (b : M.At t (.wait i true j))
    (d : half s = half t) : V M.tree s + V M.tree t = half s := by
  let D := V M.tree s + V M.tree t - half s
  suffices D = 0 from sub_eq_zero.mp this
  by_contra dn
  have chase : ∀ n : ℕ, ∃ (u v : Word) (k : ℕ),
      M.At u (.wait i false k) ∧ M.At v (.wait i true k) ∧
      n ≤ u.length ∧ half u = half v ∧ D = V M.tree u + V M.tree v - half u := by
    intro n
    induction n with
    | zero => exact ⟨s,t,j,a,b,Nat.zero_le _,d,rfl⟩
    | succ n ih =>
      obtain ⟨u,v,k,p,q,l,m,eq⟩ := ih
      cases e : M.event i k with
      | true =>
        obtain ⟨h1,h2⟩ := wait_yes p q e
        exact False.elim (dn (by rw [eq,h1,h2,zero_add,m,sub_self]))
      | false =>
        obtain ⟨p',q',r,r'⟩ := wait_no p q e
        refine ⟨_,_,_,p',q',?_,?_,?_⟩
        · simp only [pair,List.length_cons]
          omega
        · rw [half_pair,half_pair,m]
        · rw [eq,r,r',half_pair]
          linarith
  obtain ⟨n,hn⟩ := half_vanish |D| (abs_pos.mpr dn)
  obtain ⟨u,v,_,_,_,l,m,eq⟩ := chase n
  have hu := V_cap M.tree u
  have hv := V_cap M.tree v
  have small : |D| ≤ half u := by
    rw [eq]
    apply abs_le.mpr
    constructor <;> linarith [V_nn M.tree u,V_nn M.tree v]
  exact not_lt_of_ge small (hn u l)

theorem wait_pos (h : M.At s (.wait i true j)) {n : ℕ}
    (g : M.event i (j+n) = true) : 0 < V M.tree s := by
  induction n generalizing j s with
  | zero =>
    rw [Nat.add_zero] at g
    have f : M.At (pair s false true) .full := by
      simpa [advance,Free,g] using h.next false true
    rw [(h.two trivial (fun _ => rfl)).1, f.full]
    exact add_pos_of_nonneg_of_pos (V_nn _ _) (half_pos _)
  | succ n ih =>
    rw [(h.two trivial (fun _ => rfl)).1]
    cases e : M.event i j with
    | true =>
      have f : M.At (pair s false true) .full := by
        simpa [advance,Free,e] using h.next false true
      rw [f.full]
      exact add_pos_of_nonneg_of_pos (V_nn _ _) (half_pos _)
    | false =>
      have a : M.At (pair s false false) (.wait i true (j+1)) := by
        simpa [advance,Free,e] using h.next false false
      exact add_pos_of_pos_of_nonneg (ih a (by rw [show j+1+n=j+n.succ by omega]; exact g))
        (V_nn _ _)

theorem wait_miss (h : M.At s (.wait i true j)) (miss : ¬ ∃ m, M.event i m = true)
    (inc : Below S M.tree) (ps : Perfect S) : ¬ S s := by
  apply alone (fun q => ∃ k, q = .wait i true k) _ ⟨j,rfl⟩ h inc ps
  rintro _ ⟨k,rfl⟩ a b hk
  have e : M.event i k = false := Bool.eq_false_iff.mpr (fun g => miss ⟨k,g⟩)
  cases a <;> cases b <;> simp [advance,Free,e,permitted] at hk ⊢
end SecondPath.Machine

#print axioms SecondPath.Machine.wait_yes
#print axioms SecondPath.Machine.wait_no
#print axioms SecondPath.Machine.wait_mass
#print axioms SecondPath.Machine.wait_pos
#print axioms SecondPath.Machine.wait_miss
