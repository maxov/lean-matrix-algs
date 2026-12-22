import Algorithms.Machine.Algebraic.Winner
import Algorithms.Matrix.Order.Theory.Cutoff
import Algorithms.Matrix.Order.Quantile

/-! Scan negated keys in increasing order. Test the previous signed sum only between distinct levels. A hit moves the cursor to the end. -/
namespace MatrixAlgorithms.Tournament
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n p q z w : ℕ} {s t : D} {xs : List (Fin n)} {x d : Vec n} {a : ℝ}

variable {c : ℝ}

def nextLevel : Block :=
  .branch (.test .lt ![22,19])
    (.branch (.test .lt ![20,23]) (.op (.copy 4 21)) (.op (.copy 22 19)))
    (.op (.copy 22 19))

def cutStep : Block := .seq (.op (.copy 23 18)) (.seq visit nextLevel)

def scanCut : Block := .loop (belowLength 4 21) cutStep

theorem nextLevel_spec {b : ℝ} (zero : s.regs 20 = .inr 0) (prev : s.regs 22 = .inr (-c))
    (curr : s.regs 19 = .inr (-b)) (sum : s.regs 23 = .inr (-a))
    (stop : s.regs 21 = .inl p) (fit : p < 2^w) :
    ExecWithin w nextLevel s
      (if b < c ∧ a < 0 then s.set 4 (.inl p) else s.set 22 (.inr (-b))) 4 := by
  have order := lt_eval w prev curr
  have neg := lt_eval w zero sum
  by_cases low : b < c
  · have yes : (Cond.test (M := real) .lt ![22,19]).eval w s = some true :=
      order.trans (by simp [low])
    by_cases hit : a < 0
    · rw [ite_eq_left ⟨low,hit⟩]
      exact ⟨3,by decide,.branch_pos (n := 2) yes (.branch_pos (n := 1)
        (neg.trans (by simp [hit])) (exec_copy stop fit))⟩
    rw [ite_eq_right (fun h => hit h.2)]
    exact ⟨4,le_rfl,.branch_pos (n := 3) yes (.branch_neg (n := 1)
      (neg.trans (by simp [hit])) (exec_realCopy curr))⟩
  rw [ite_eq_right (fun h => low h.1)]
  exact ⟨3,by decide,.branch_neg (n := 1) (order.trans (by simp [low])) (exec_realCopy curr)⟩

theorem Scanning.cut (h : Scanning (-x) d w p q z xs (-a) s)
    (stop : s.regs 21 = .inl (p+xs.length)) (prev : s.regs 22 = .inr (-c)) :
    ∃ t, ExecWithin w scanCut s t (14*xs.length+2) ∧
      t.regs 22 = .inr (-Order.cutoff x d xs c a) := by
  induction xs generalizing p a c s with
  | nil =>
    exact ⟨_,.loop_exit ((wordLt_eval h.room h.room h.cursor stop).trans (by simp)),prev⟩
  | cons i xs ih =>
    have room := h.room
    rw [List.length_cons,Nat.add_comm xs.length 1,← Nat.add_assoc] at room stop
    have yes := (wordLt_eval (by omega : p < 2^w) room h.cursor stop).trans
      (show some (decide (p < p+1+xs.length)) = some true by simp; omega)
    let u := s.set 23 (.inr (-a))
    have save : Exec w (.op (.copy 23 18)) s u 1 := exec_realCopy h.target
    have start : Scanning (-x) d w p q z (i::xs) (-a) u :=
      ⟨h.one,h.cursor,h.keys,h.weights,h.target,h.zero,h.data,h.mass,h.order,h.room,h.keyFit,h.weightFit⟩
    obtain ⟨v,read,tail,key⟩ := start.visit_spec
    have e := Frame.scratch read.within {4,8,9,10,18,19} (by decide)
    have lim : v.regs 21 = .inl (p+1+xs.length) := (e.reg _ (by decide)).trans stop
    have old : v.regs 22 = .inr (-c) := (e.reg _ (by decide)).trans prev
    have edge := nextLevel_spec (b := x i) (a := a) tail.zero old key (e.reg _ (by decide)) lim room
    have step := save.within.seq (read.within.seq edge)
    rw [Order.cutoff,List.length_cons]
    split
    next hit =>
      rw [ite_eq_left hit] at step
      have no := (wordLt_eval room room
        (show (v.set 4 (.inl (p+1+xs.length))).regs 4 = .inl (p+1+xs.length) from rfl)
        (show (v.set 4 (.inl (p+1+xs.length))).regs 21 = .inl (p+1+xs.length) from lim)).trans
        (by simp : some (decide (p+1+xs.length < p+1+xs.length)) = some false)
      have done : ExecWithin w scanCut _ _ 2 := .loop_exit no
      exact ⟨_,(Cslib.Program.ExecWithin.loop_iter yes step done).mono (by omega),old⟩
    next go =>
      rw [ite_eq_right go] at step
      rw [show -a - d i = -(a+d i) by ring] at tail
      have rest : Scanning (-x) d w (p+1) q z xs (-(a+d i)) (v.set 22 (.inr (-x i))) :=
        ⟨tail.one,tail.cursor,tail.keys,tail.weights,tail.target,tail.zero,tail.data,tail.mass,
          tail.order,tail.room,tail.keyFit,tail.weightFit⟩
      obtain ⟨t,run,out⟩ := ih (c := x i) rest lim rfl
      exact ⟨_,(Cslib.Program.ExecWithin.loop_iter yes step run).mono (by omega),out⟩

end
end MatrixAlgorithms.Tournament
