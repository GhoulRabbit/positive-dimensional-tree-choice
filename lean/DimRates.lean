import DimSparse
import DimForcing

/-!
# Preserving a family of cut values and recognizing dimension one

A union of locally positive trees preserves every value in the family.
The integer-indexed exponents 1 - 1/d approach one from below.
-/
noncomputable section
namespace SecondPath

variable {S T : Tree} {s : Word}
def core (T : Tree) (W : ℕ → Weight) : Tree := fun s => ∃ n, live T (W n) s

theorem simultaneous (hd : Down T) (W : ℕ → Weight) (hp : ∀ n s, 0 < W n s)
    (hz : ∀ n, GoesToZero (W n)) (h0 : ∃ n, 0 < value T (W n) []) :
    Perfect (core T W) ∧ Below (core T W) T ∧
    (∀ n, value (core T W) (W n) [] = value T (W n) []) ∧
    (∀ s, core T W s ↔ ∃ n, ∃ q : ℚ, 0 < q ∧ Bound T (W n) s q) := by
  have nn n := fun s => (hp n s).le
  have inc : Below (core T W) T := by
    rintro s ⟨n,h⟩
    exact live_sub (nn n) _ h
  refine ⟨⟨h0,?_,?_⟩,inc,?_,?_⟩
  · rintro b s ⟨n,h⟩
    exact ⟨n,live_down (hp n) hd b _ h⟩
  · rintro s ⟨n,h⟩
    obtain ⟨t,u,a,b⟩ := live_forks (nn n) (hz n) h
    exact ⟨t,u,⟨n,a⟩,⟨n,b⟩⟩
  · intro n
    have l : Below (live T (W n)) (core T W) := fun _ h => ⟨n,h⟩
    exact le_antisymm (value_mono (nn n) inc _)
      ((live_value (T := T) (nn n)).symm.le.trans (value_mono (nn n) l _))
  · intro t
    exact exists_congr (fun n => live_iff (nn n))

def Rich (T : Tree) := ∀ d : ℕ, 2 ≤ d → 0 < value T (exponent d) []
theorem exp_pos (d : ℕ) (s : Word) : 0 < exponent d s := dyad_pos _
theorem exp_nn (d : ℕ) (s : Word) : 0 ≤ exponent d s := (exp_pos _ _).le

theorem exp_limit (d : ℕ) (hd : 2 ≤ d) : GoesToZero (exponent d) := by
  intro r hr
  obtain ⟨k,hk⟩ := dyad_small hr
  refine ⟨2*k,fun t ht => lt_of_le_of_lt (dyad_anti ?_) hk⟩
  have h := Nat.div_le_div_left (a := t.length) hd (show 0 < 2 by decide)
  omega

theorem rich_output (hd : Down T) (h : Rich T) :
    ∃ S, Perfect S ∧ Below S T ∧ Rich S ∧
      (∀ s, S s ↔ ∃ n, ∃ q : ℚ, 0 < q ∧ Bound T (exponent (n+2)) s q) := by
  obtain ⟨p,i,k,b⟩ := simultaneous hd (fun n => exponent (n+2))
    (fun n => exp_pos _) (fun n => exp_limit (n+2) (by omega)) ⟨0,h 2 le_rfl⟩
  refine ⟨_,p,i,?_,b⟩
  intro d g
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' g
  exact (h _ g).trans_eq (k n).symm

theorem exp_pinned {d : ℕ} (h : d ∣ s.length+1) (b : Bool) :
    exponent d (b :: s) = exponent d s := by
  simp only [exponent,List.length_cons,Nat.succ_div_of_dvd h,Nat.succ_sub_succ_eq_sub]

theorem exp_free {d : ℕ} (h : ¬ d ∣ s.length+1) (b : Bool) :
    exponent d (b :: s) = exponent d s / 2 := by
  simp only [exponent,List.length_cons,Nat.succ_div_of_not_dvd h]
  rw [show s.length + 1 - s.length/d = s.length - s.length/d + 1 from by
    have := Nat.div_le_self s.length d
    omega,dyad_step]

theorem rich_breaks (h : Rich S) (p : ℕ) (hp : 0 < p) :
    ∃ t : Word, p ∣ t.length + 1 ∧ S (true :: t) := by
  by_contra! absent
  let w := exponent (p*2)
  have nn := exp_nn (p*2)
  have hp' := h (p*2) (by omega)
  obtain ⟨l,hl⟩ := dyad_small hp'
  let k := (2*l)*p
  have estimate : ∀ m (t : Word), t.length+m=k →
        value S w t ≤ dyad (t.length - t.length/p + l) := by
    intro m
    induction m with
    | zero =>
      intro t ht
      have eq : t.length = k := by omega
      apply (value_le nn (.stop t)).trans
      unfold exponent
      rw [eq,← Nat.div_div_eq_div_mul,show k/p=2*l from Nat.mul_div_left _ hp]
      apply dyad_anti
      have a : 2*l ≤ k := Nat.le_mul_of_pos_right _ hp
      omega
    | succ m ih =>
      intro t ht
      have a := ih (false :: t) (by simp;omega)
      have b := ih (true :: t) (by simp;omega)
      apply (value_split_le nn t).trans
      by_cases z : p ∣ t.length+1
      · rw [value_empty nn (absent t z), add_zero]
        simpa only [List.length_cons,Nat.succ_div_of_dvd z,Nat.succ_sub_succ_eq_sub] using a
      · have f := add_le_add a b
        have r : t.length + 1 - t.length/p + l = t.length - t.length/p + l + 1 := by
          have := Nat.div_le_self t.length p
          omega
        simpa only [List.length_cons,Nat.succ_div_of_not_dvd z,r,dyad_step,add_halves] using f
  have lim := estimate k [] (by simp)
  exact (not_lt_of_ge (by simpa [w] using lim)) hl

theorem live_root {w : Weight} (hd : Down T) (hw : ∀ t, 0 < w t)
    (h : 0 < value T w s) : 0 < value T w [] := by
  have m : live T w s := h
  exact (live_down hw hd).suffix (s := []) (t := s) ⟨s,by simp⟩ m
end SecondPath

#print axioms SecondPath.simultaneous
#print axioms SecondPath.exp_pos
#print axioms SecondPath.exp_nn
#print axioms SecondPath.exp_limit
#print axioms SecondPath.rich_output
#print axioms SecondPath.exp_pinned
#print axioms SecondPath.exp_free
#print axioms SecondPath.rich_breaks
#print axioms SecondPath.live_root
