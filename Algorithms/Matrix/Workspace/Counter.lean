import Algorithms.Machine.RAM.Counted
import Algorithms.Matrix.Workspace.Batch

/-! Run a prescribed number of iterations, independent of the address width. The counter is an exact real and is never used as an address. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

def put (s : Machine) (r : Slot) (v : ℝ) := s.set (saved 24 r) (.inr v)

theorem get_put (s : Machine) (r : Slot) (v : ℝ) : get (put s r v) r = .inr v :=
  Function.update_self ..

theorem get_other (s : Machine) (v : ℝ) (ne : p ≠ r) : get (put s r v) p = get s p := by
  have : saved 24 p ≠ saved 24 r := by
    intro eq
    have : 24+p.val = 24+r.val := congrArg Fin.val eq
    exact ne (Fin.ext (Nat.add_left_cancel this))
  exact Function.update_of_ne this _ _

theorem Ready.put_field (h : Ready w a s) (lo : 34 ≤ r.val) (v : ℝ) : Ready w a (put s r v) := by
  refine ⟨?_,fun i => (get_other (r := r) s v ?_).trans (h.ptr i),
    (get_other (r := r) s v (by intro bad; subst r; contradiction)).trans h.zero,(get_other (r := r) s v (by intro bad; subst r; contradiction)).trans h.one,h.fit⟩
  · intro j
    change real.validMove w (get (put s r v) j) = true
    by_cases eq : j = r
    · rw [eq,get_put]; rfl
    rw [get_other _ _ eq]
    exact h.valid j
  · have : (slot i).val = i.val := rfl
    intro bad; subst r; omega

def advancing (p r : Slot) (body : Program) : Program :=
  .seq (.op (.const (saved 24 r) (.rational 0))) <|
  .loop (.test .lt ![saved 24 r,saved 24 p]) body

theorem checked_advancing {body : Program} {B : ℕ} (p r : Slot)
    (I : ℕ → Machine → Prop) (start : I 0 (put s r 0))
    (header : ∀ i d, I i d → get d p = .inr (n : ℝ))
    (step : ∀ i d, I i d → i < n → get d r = .inr (i : ℝ) →
      ∃ e j, Clock.Checked w body d e b B ∧ i < j ∧ j ≤ n ∧ I j e ∧ get e r = .inr (j : ℝ) ∧
        ∀ l, 64+32*a ≤ l → e.mem l = d.mem l) :
    ∃ t, Clock.Checked w (advancing p r body) s t (1+(n*(b+2)+2)) (1+((64+32*a)+(B+2))) ∧
      I n t := by
  let J (i : ℕ) (d : Machine) := I i d ∧ get d r = .inr (i : ℝ)
  have guard (i d) (h : J i d) :
      (Cond.test (M := real) .lt ![saved 24 r,saved 24 p]).eval w d = some (decide (i < n)) := by
    have test := lt_eval (s := d) (a := saved 24 r) (b := saved 24 p)
      (x := (i : ℝ)) (y := (n : ℝ)) w h.2 (header i d h.1)
    simpa only [Nat.cast_lt] using test
  obtain ⟨t,run,out⟩ := Clock.Checked.advancing (c := body) (m := b) (B := B)
    (Finset.range (64+32*a)) J guard
    (show J 0 (put s r 0) from ⟨start,by rw [get_put,Nat.cast_zero]⟩) (by
      intro i d h lt
      obtain ⟨e,j,pass,inc,le,next,eq,high⟩ := step i d h.1 lt h.2
      refine ⟨e,j,pass,inc,le,⟨next,eq⟩,fun _ no => (no (Set.mem_univ _)).elim,?_⟩
      intro k no
      exact high k (by simpa using no))
  rw [Finset.card_range] at run
  exact ⟨t,Clock.Checked.prepend (exec_zero (s := s) (dst := saved 24 r)).within run,out.1⟩

def counted (p q r : Slot) (body : Program) : Program :=
  advancing p r (.seq body (.op (.alu .add (saved 24 r) ![saved 24 r,saved 24 q])))

theorem checked_counted {body : Program} {B : ℕ} (p q r : Slot)
    (I : ℕ → Machine → Prop) (start : I 0 s)
    (header : ∀ i d, I i d → get d p = .inr (n : ℝ) ∧ get d q = .inr 1)
    (keep : ∀ i d, I i d → ∀ v, I i (put d r v))
    (step : ∀ i d, I i d → i < n → get d r = .inr (i : ℝ) →
      ∃ e, Clock.Checked w body d e b B ∧ I (i+1) e ∧ get e r = get d r ∧
        ∀ l, 64+32*a ≤ l → e.mem l = d.mem l) :
    ∃ t, Clock.Checked w (counted p q r body) s t (1+(n*(b+1+2)+2)) (1+((64+32*a)+(B+1+2))) ∧
      I n t := by
  apply checked_advancing (a := a) p r I (keep _ _ start _) (fun i d h => (header i d h).1)
  intro i d h lt idx
  obtain ⟨e,pass,next,eq,high⟩ := step i d h lt idx
  have inc := exec_add (s := e) (w := w) (dst := saved 24 r) (a := saved 24 r)
    (b := saved 24 q) (x := (i : ℝ)) (y := 1) (eq.trans idx) (header _ _ next).2
  exact ⟨put e r (i+1),i+1,pass.append inc,by omega,lt,keep _ _ next _,
    by rw [get_put,Nat.cast_succ],high⟩

theorem counted_spec {body : Program} (p q r : Slot)
    (I : ℕ → Machine → Prop) (start : I 0 s)
    (header : ∀ i d, I i d → get d p = .inr (n : ℝ) ∧ get d q = .inr 1)
    (keep : ∀ i d, I i d → ∀ v, I i (put d r v))
    (step : ∀ i d, I i d → i < n → get d r = .inr (i : ℝ) →
      ∃ e, ExecWithin w body d e b ∧ I (i+1) e ∧ Before a d e j) :
    ∃ t, Clock.Checked w (counted p q r body) s t (1+(n*(b+1+2)+2)) (1+((64+32*a)+(b+1+2))) ∧
      I n t := by
  apply checked_counted (a := a) (B := b) p q r I start header keep
  intro i d h lt idx
  obtain ⟨e,pass,next,fr⟩ := step i d h lt idx
  exact ⟨e,Clock.Checked.of_within pass,next,congrFun fr.regs r,fr.high⟩

end
end MatrixAlgorithms.Workspace
