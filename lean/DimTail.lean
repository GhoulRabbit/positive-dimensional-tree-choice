import DimCube
import DimChoice

/-!
# Coding an arbitrary path while keeping local dimension one

Even-indexed reserved positions carry the path, odd-indexed ones
are fixed to zero. The choice of a point when proving nonemptiness
is separate from the tests defining the input and the decoder.
-/
namespace SecondPath
def project (x : Bits) : Bits := fun i => x (pos (2*i))
def Tail (U : Tree) : Body := fun x =>
  thru U (project x) ∧ ∀ i, x (pos (2*i+1)) = false

variable {U : Tree} {E : Allowed} {x y : Bits} {k n : ℕ}

theorem project_same (h : Same x y (pos (2*n))) : Same (project x) (project y) n :=
  fun i hi => h _ (pos_mono (show 2*i < 2*n by omega))

theorem tail_closed (U : Tree) : Closed (Tail U) := by
  intro x g
  by_cases h : thru U (project x)
  · obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, x (pos (2*i+1)) = false from
      fun p => g ⟨h,p⟩)
    exact ⟨pos (2*i+1)+1, fun y hy p => hi ((hy _ (by omega)).trans (p.2 i))⟩
  · obtain ⟨m,hm⟩ := closed_thru U _ h
    exact ⟨pos (2*m),fun _ hy a => hm _ (project_same hy) a.1⟩

open Classical in
noncomputable def place (x : Bits) (k : ℕ) : Bool :=
  if h : ∃ i, k = pos (2*i) then x h.choose else false

theorem placed (x : Bits) : project (place x) = x := by
  funext i
  have h : ∃ j, pos (2*i) = pos (2*j) := ⟨i,rfl⟩
  rw [project,place,dif_pos h]
  have g := pos_mono.injective h.choose_spec
  rw [show h.choose = i by omega]

theorem tail_exists (h : thru U x) : Tail U (place x) := by
  refine ⟨by rwa [placed],?_⟩
  intro i
  have g : ¬ ∃ j, pos (2*i+1) = pos (2*j) := by
    rintro ⟨j,e⟩
    have k := pos_mono.injective e
    omega
  rw [place,dif_neg g]

theorem tail_zeros (U : Tree) (n : ℕ) :
    ∃ j, n ≤ j ∧ ∀ x, Tail U x → x j = false := by
  have h : 2*n+1 ≤ pos (2*n+1) := pos_mono.id_le (2*n+1)
  exact ⟨pos (2*n+1),by omega,fun _ hx => hx.2 n⟩

theorem tail_agree (h : Tail U x) (e : ∀ i, y (pos i) = x (pos i)) : Tail U y := by
  have k : project y = project x := funext fun _ => e _
  exact ⟨by rw [k]; exact h.1,fun i => (e _).trans (h.2 i)⟩

theorem tail_rich (U : Tree) : LocalFull (Tail U) := by
  intro x h n
  refine subcube_local 0 0 x ?_ (Same.refl _ _)
  exact fun _ g => tail_agree h (fun i => g _ (.inr ⟨i,by rw [zero_add]⟩))

def OracleTree (E : Allowed) (U : Tree) := stem (Columns E (Tail U))

theorem column_fibre (h : Columns E (Tail U) x) (hx : First x k)
    (hy : Cube (sparse (k+1) (k+1)) x y) : Columns E (Tail U) y := by
  have h' := hx.transfer (show Same x y (k+1) from fun i hi => (hy i (.inl hi)).symm)
  intro j hj
  rw [hj.unique h']
  exact ⟨(h k hx).1, tail_agree (h k hx).2 (fun i => hy _ (.inr ⟨i,rfl⟩))⟩

theorem columns_rich (e : ∃ i, E i) (p : ∃ x, thru U x) :
    LocalFull (Columns E (Tail U)) := by
  intro x h n
  by_cases hx : x = zeros
  · subst x
    obtain ⟨i,hi⟩ := e
    obtain ⟨z,hz⟩ := p
    have a := valid_column hi (tail_exists hz) n
    have k := first_column (Nat.pair i n) (place z)
    exact subcube_local _ _ _ (fun _ => column_fibre a k)
      (k.2.symm.cut (Nat.right_le_pair i n))
  · obtain ⟨j,hj⟩ := has_first hx
    exact subcube_local _ _ _ (fun _ => column_fibre h hj) (Same.refl _ _)
end SecondPath

#print axioms SecondPath.project_same
#print axioms SecondPath.tail_closed
#print axioms SecondPath.placed
#print axioms SecondPath.tail_exists
#print axioms SecondPath.tail_zeros
#print axioms SecondPath.tail_agree
#print axioms SecondPath.tail_rich
#print axioms SecondPath.column_fibre
#print axioms SecondPath.columns_rich
