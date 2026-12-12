import DimCube
import DimForcing

/-!
# Extracting countably many distinct branches

Once membership in a perfect tree can be decided, following it
requires a single child query per new bit. The separation of the
branches is witnessed by explicit coordinates.
-/
noncomputable section
namespace SecondPath
variable {s t : Word} {x : Bits} {T : Tree}

def spell : Word → Bits
  | [] => zeros
  | a :: s => extend (spell s) s.length a

theorem spelled (s : Word) : seg (spell s) s.length = s := by
  induction s with
  | nil => rfl
  | cons b s ih => exact seg_extend _ _ ih

theorem seg_suffix {k m : ℕ} (e : k ≤ m) (x : Bits) : Above (seg x k) (seg x m) := by
  induction m,e using Nat.le_induction with
  | base => exact Above.self _
  | succ m _ ih => exact ih.next _

theorem above_read (h : Above s t) (e : seg x t.length = t) : seg x s.length = s := by
  obtain ⟨a,rfl⟩ := h
  induction a with
  | nil => exact e
  | cons b a ih =>
    rw [List.cons_append,List.length_cons,seg,List.cons.injEq] at e
    exact ih e.2

open Classical in
def chooseChild (T : Tree) (s : Word) := if T (false :: s) then false else true

def continueAt (T : Tree) (s : Word) : ℕ → Word
  | 0 => s
  | k+1 => chooseChild T (continueAt T s k) :: continueAt T s k

def follow (T : Tree) (s : Word) : Bits :=
  fun j => if j < s.length then spell s j else chooseChild T (continueAt T s (j-s.length))

theorem follows (T : Tree) (s : Word) (k : ℕ) :
    seg (follow T s) (s.length+k) = continueAt T s k := by
  induction k with
  | zero =>
    have g : Same (follow T s) (spell s) s.length := fun i hi => if_pos hi
    exact (same_seg.mp g).trans (spelled s)
  | succ k ih =>
    rw [Nat.add_succ,seg,ih,continueAt]
    have h : follow T s (s.length+k) = chooseChild T (continueAt T s k) := by
      simp [follow]
    rw [h]

theorem Perfect.extend (h : Perfect T) (hs : T s) :
    thru T (follow T s) ∧ seg (follow T s) s.length = s := by
  have start : seg (follow T s) s.length = s := follows T s 0
  refine ⟨?_,start⟩
  intro n
  rcases le_total n s.length with g | g
  · exact h.down.suffix (seg_suffix g _) (by rwa [start])
  have k : ∀ m, T (continueAt T s m) := by
    intro m
    induction m with
    | zero => exact hs
    | succ m ih =>
      rw [continueAt,chooseChild]
      split
      · assumption
      next no =>
        obtain ⟨a,ha⟩ := h.child ih
        cases a
        · exact (no ha).elim
        · exact ha
  rw [← Nat.add_sub_of_le g,follows]
  exact k _

def Deviates (T : Tree) (x : Bits) (l : ℕ) (p : ℕ × Bits) :=
  l ≤ p.1 ∧ thru T p.2 ∧ Same x p.2 l ∧ x p.1 ≠ p.2 p.1

theorem Perfect.other (h : Perfect T) (hx : thru T x) (n : ℕ) :
    ∃ p, Deviates T x n p := by
  obtain ⟨t,ht,a,b⟩ := h.forks _ (hx n)
  let u := !(x t.length)
  have hu : T (u :: t) := by cases u <;> assumption
  let y := follow T (u :: t)
  obtain ⟨hy,e⟩ := h.extend hu
  rw [List.length_cons,seg,List.cons.injEq] at e
  have same := above_read ht e.2
  rw [seg_len] at same
  refine ⟨(t.length,y),?_,hy,same_seg.mpr same.symm,?_⟩
  · obtain ⟨v,rfl⟩ := ht
    simp
  · change x t.length ≠ follow T (u :: t) t.length
    rw [e.1]
    simp [u]

theorem Perfect.sequence (h : Perfect T) :
    ∃ f : ℕ → Bits, (∀ i, thru T (f i)) ∧ Function.Injective f := by
  obtain ⟨hx,_⟩ := h.extend h.root
  let x := follow T []
  let a := fun n => (h.other hx n).choose
  let n : ℕ → ℕ := Nat.rec 0 (fun _ m => (a m).1 + 1)
  have k (i : ℕ) : Deviates T x (n i) (a (n i)) := (h.other hx _).choose_spec
  have next (i : ℕ) : n (i+1) = (a (n i)).1 + 1 := rfl
  have mono : StrictMono n := strictMono_nat_of_lt_succ (fun i =>
    by rw [next]; exact Nat.lt_succ_of_le (k i).1)
  have diff (i j : ℕ) (hi : i < j) : (a (n i)).2 ≠ (a (n j)).2 := by
    intro eq
    have r := mono.monotone (show i+1 ≤ j from hi)
    rw [next] at r
    exact (k i).2.2.2 (((k j).2.2.1 _ r).trans (congrFun eq.symm _))
  refine ⟨fun i => (a (n i)).2, fun i => (k i).2.1, ?_⟩
  intro i j e
  rcases lt_trichotomy i j with p | p | p
  · exact (diff i j p e).elim
  · exact p
  · exact (diff j i p e.symm).elim
end SecondPath

#print axioms SecondPath.spelled
#print axioms SecondPath.seg_suffix
#print axioms SecondPath.above_read
#print axioms SecondPath.follows
#print axioms SecondPath.Perfect.extend
#print axioms SecondPath.Perfect.other
#print axioms SecondPath.Perfect.sequence
