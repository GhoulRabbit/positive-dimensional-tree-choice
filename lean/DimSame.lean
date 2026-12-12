import DimReader
import DimNull

/-!
# Null closed sets of known dimension one

No quantitative oracle for the value of the dimension can evade the
lower bound. The finite tests, full dimension, nullity, existence of
solutions and decoding of every perfect solution hold for one input.
-/
namespace SecondPath.Protocol

variable {x : Input} {s : Word} {n : ℕ}

theorem paid_upper (h : phase s = .paid n) (k : ℕ) (hk : s.length ≤ k) :
    value (coding x) unitCost s ≤ dyad (s.length + (k/period n - s.length/period n)) := by
  suffices ∀ m (t : Word), t.length+m=k → phase t = .paid n →
      value (coding x) unitCost t ≤ dyad (t.length + (k/period n - t.length/period n))
    from this (k-s.length) s (by omega) h
  intro m
  induction m with
  | zero =>
    intro t e _
    have a : k = t.length := by omega
    rw [a,Nat.sub_self,Nat.add_zero]
    exact value_le unit_nn (.stop t)
  | succ m ih =>
    intro t e g
    have l := ih (false :: t) (by simp;omega) (paid_forever g _)
    have r := ih (true :: t) (by simp;omega) (paid_forever g _)
    apply (value_split_le unit_nn t).trans
    by_cases z : period n ∣ t.length+1
    · have zz : ¬ coding x (true :: t) := fun a => ((paid_legal g).mp a).2 z
      rw [value_empty unit_nn zz,add_zero]
      have a := Nat.div_le_div_right (c := period n) (show t.length+1 ≤ k by omega)
      rw [List.length_cons] at l
      rwa [show t.length + 1 + (k/period n - (t.length+1)/period n) =
        t.length + (k/period n - t.length/period n) from by
          have := Nat.succ_div_of_dvd z
          omega] at l
    · have u := add_le_add l r
      have b : t.length+1 + (k/period n - t.length/period n) =
          t.length + (k/period n - t.length/period n) + 1 := by omega
      simpa only [List.length_cons,Nat.succ_div_of_not_dvd z,b,dyad_step,add_halves] using u

theorem paid_null (h : phase s = .paid n) : value (coding x) unitCost s = 0 := by
  refine le_antisymm (le_of_not_gt ?_) (value_nn unit_nn _)
  intro g
  obtain ⟨k,hk⟩ := dyad_small g
  have a : 0 < period n := by unfold period;positivity
  have u : s.length ≤ (k+s.length)*period n :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ a)
  have b := paid_upper (x := x) h _ u
  rw [Nat.mul_div_left _ a] at b
  have := Nat.div_le_self s.length (period n)
  exact (not_lt_of_ge (b.trans (dyad_anti (by omega)))) hk

theorem zero_measure (x : Input) : value (coding x) unitCost [] = 0 := by
  refine le_antisymm (le_of_not_gt ?_) (value_nn unit_nn _)
  intro h
  let T := live (coding x) unitCost
  have d : Down T := live_down (fun _ => dyad_pos _) (hereditary x)
  have rich : Rich T := by
    intro k _
    have g : 0 < value T unitCost [] := h.trans_eq (live_value unit_nn).symm
    apply g.trans_le
    apply le_value
    intro a c
    obtain ⟨_,m,u⟩ := raise_cost (u := unitCost) (fun _ => dyad_anti (Nat.sub_le _ _)) c
    exact (value_le unit_nn u).trans m
  obtain ⟨s,n,_,hs,z,_⟩ := big_root (x := x) (live_sub unit_nn) d rich 0
  exact (ne_of_gt (show 0 < value (coding x) unitCost s from hs)) (paid_null z)

theorem full_dimension_instance (x : Input) :
    Down (coding x) ∧ (∀ s, coding x s ↔ ∀ t, check x t s = true) ∧
    Rich (coding x) ∧ value (coding x) unitCost [] = 0 ∧
    (∃ S, Perfect S ∧ Below S (coding x) ∧ Rich S) ∧
    (∀ S, Perfect S → Below S (coding x) → Rich S →
      (∀ i, ∃ s, Walk S i s) ∧ ∀ i s, Walk S i s →
        (S (askYes s) ↔ FiniteRow x i) ∧
        (S (askYes s) → ∃ j, hit S (askYes s) j ∧ ∀ k, hit S (askYes s) k → k=j)) := by
  obtain ⟨U,p,i,r,_⟩ := rich_output (hereditary x) (rich_input x)
  exact ⟨hereditary x,fun _ => Iff.rfl,rich_input x,zero_measure x,⟨U,p,i,r⟩,
    fun _ ps inc g => ⟨walk_exists inc ps g,fun _ _ h => h.reads inc ps g⟩⟩
end SecondPath.Protocol

#print axioms SecondPath.Protocol.paid_upper
#print axioms SecondPath.Protocol.paid_null
#print axioms SecondPath.Protocol.zero_measure
#print axioms SecondPath.Protocol.full_dimension_instance
