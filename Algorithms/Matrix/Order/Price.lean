import Algorithms.Machine.Algebraic.Winner
import Algorithms.Matrix.Order.Quantile

/-! Price for fractional selection from negated priorities. If the budget exceeds the available mass, return zero without sorting. Empty vectors are allowed. -/
namespace MatrixAlgorithms.Tournament
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n p q z w : ℕ} {s t : D} {xs : List (Fin n)} {x d : Vec n} {a : ℝ}

def price (x d : Vec n) (a : ℝ) :=
  if a ≤ ∑ i, d i then max 0 (-(Order.quantile x d Finset.univ a).1) else 0

def positivePart : Block :=
  .seq (.op (.alu .neg 19 ![19])) (takeMax 19 21)

def priceStep : Block :=
  .branch (.test .lt ![11,18]) (.op (.const 19 (.rational 0)))
    (.seq weighted positivePart)

theorem positivePart_spec (zero : s.regs 21 = .inr 0) (src : s.regs 19 = .inr a) (w : ℕ) :
    ∃ t, Exec w positivePart s t 3 ∧ t.regs 19 = .inr (max 0 (-a)) ∧ t.mem = s.mem := by
  let u := s.set 19 (.inr (-a))
  obtain ⟨t,run,out,fr⟩ := takeMax_spec (s := u) (a := 19) (b := 21) (x := -a) (y := 0)
    w (by simp [u,Data.set]) zero
  rw [max_comm] at out
  exact ⟨t,(exec_neg src).seq run,out,fr.mem_eq⟩

theorem priceStep_spec (h : Input w n q p s) (keys : Holds s q x) (mass : Holds s z d)
    (base : s.regs 17 = .inl z) (left : z+n ≤ p) (target : s.regs 18 = .inr a)
    (zero : s.regs 21 = .inr 0) (total : s.regs 11 = .inr (∑ i, d i))
    (nn : ∀ i, 0 ≤ d i) (pos : 0 < a) :
    ∃ t, ExecWithin w priceStep s t (weightedTime n + 5) ∧ t.regs 19 = .inr (price x d a) ∧
      Outside s t p (4*n+1) := by
  have cmp := lt_eval w total target
  unfold price
  split
  next fit =>
    obtain ⟨u,⟨j,le,run⟩,val,keep,fr⟩ := weighted_spec h keys mass base left target nn pos fit
    obtain ⟨t,last,out,mem⟩ := positivePart_spec ((keep 21 (by decide)).trans zero) val w
    exact ⟨t,⟨j+3+2,by omega,.branch_neg (cmp.trans (by simp [not_lt.mpr fit])) (run.seq last)⟩,
      out,fun i hi => (congrFun mem i).trans (fr i hi)⟩
  next no =>
    exact ⟨s.set 19 (.inr 0),⟨2,by omega,.branch_pos (cmp.trans (by simp [not_le.mp no])) exec_zero⟩,
      rfl,fun _ _ => rfl⟩

def findPrice : Block :=
  .seq Kernel.sum <| .seq (.op (.copy 4 22)) priceStep

def priceTime (n : ℕ) := (1+(1+(n*6+2)))+(1+(weightedTime n+5))

theorem findPrice_spec (h : Bounds s n) (zero : s.regs 0 = .inl 0)
    (keys : s.regs 7 = .inl q) (src : s.regs 4 = .inl z) (base : s.regs 17 = .inl z)
    (target : s.regs 18 = .inr a) (nil : s.regs 21 = .inr 0) (dest : s.regs 22 = .inl p)
    (left : q+n ≤ p) (right : z+n ≤ p) (room : p+4*n+1 < 2^w) (wide : 2 < 2^w)
    (data : Holds s q x) (mass : Holds s z d) (nn : ∀ i, 0 ≤ d i) (pos : 0 < a) :
    ∃ t, ExecWithin w findPrice s t (priceTime n) ∧ t.regs 19 = .inr (price x d a) ∧
      Outside s t p (4*n+1) := by
  obtain ⟨u,sum,val,k,mem⟩ := Kernel.sum_spec h src (by omega : n < 2^w) (by omega) mass
  let v := u.set 4 (.inl p)
  have move : Exec w (.op (.copy 4 22)) u v 1 :=
    exec_copy ((k _ (by decide)).trans dest) (by omega)
  have keep (j : Reg) (ok : Protected j) (ne : j ≠ 4) : v.regs j = s.regs j :=
    (Function.update_of_ne ne _ _).trans (k _ ok)
  have header : Input w n q p v :=
    ⟨⟨(keep _ (by decide) (by decide)).trans h.one,(keep _ (by decide) (by decide)).trans h.len⟩,
      (keep _ (by decide) (by decide)).trans zero,rfl,
      (keep _ (by decide) (by decide)).trans keys,left,room,wide⟩
  obtain ⟨t,run,out,fr⟩ := priceStep_spec header (x := x) (d := d)
    (fun i => (congrFun mem _).trans (data i)) (fun i => (congrFun mem _).trans (mass i))
    ((keep _ (by decide) (by decide)).trans base) right
    ((keep _ (by decide) (by decide)).trans target) ((keep _ (by decide) (by decide)).trans nil)
    val nn pos
  exact ⟨_,sum.seq (move.within.seq run),out,fun i hi => (fr _ hi).trans (congrFun mem i)⟩

end
end MatrixAlgorithms.Tournament
