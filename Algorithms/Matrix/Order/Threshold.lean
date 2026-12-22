import Algorithms.Matrix.Order.Theory.Weighted
import Algorithms.Matrix.Order.Middle

/-! Follow the sorted indices, subtracting weights until a positive target is met. The last key read is the lower weighted quantile. -/
namespace MatrixAlgorithms.Tournament
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n p q z w : ℕ} {s t : D} {xs : List (Fin n)} {x d : Vec n} {a : ℝ}

structure Scanning (x d : Vec n) (w p q z : ℕ) (xs : List (Fin n)) (a : ℝ) (s : D) : Prop where
  one : s.regs 1 = .inl 1
  cursor : s.regs 4 = .inl p
  keys : s.regs 7 = .inl q
  weights : s.regs 17 = .inl z
  target : s.regs 18 = .inr a
  zero : s.regs 20 = .inr 0
  data : Holds s q x
  mass : Holds s z d
  order : OutputsSlice s.mem p (xs.map (fun i => .inl i.val))
  room : p+xs.length < 2^w
  keyFit : q+n ≤ 2^w
  weightFit : z+n ≤ 2^w

def visit : Block :=
  .seq (.op (.load 8 4)) <| .seq (.op (.alu .wordAdd 4 ![4,1])) <|
  .seq (loadAt 19 10 7 8) <| .seq (loadAt 9 10 17 8) (.op (.alu .sub 18 ![18,9]))

def untilWeight : Block := .loop (.test .lt ![20,18]) visit

theorem Scanning.visit_spec {i : Fin n} (h : Scanning x d w p q z (i::xs) a s) :
    ∃ t, Exec w visit s t 7 ∧ Scanning x d w (p+1) q z xs (a-d i) t ∧
      t.regs 19 = .inr (x i) := by
  have room := h.room
  rw [List.length_cons] at room
  have k := h.keyFit
  have b := h.weightFit
  have ord := h.order
  rw [List.map_cons,outputsSlice_cons] at ord
  have read := exec_read (dst := 8) h.cursor ord.1 (by omega : p < 2^w)
    (decide_eq_true (by omega : i.val < 2^w))
  refine ⟨_,read.seq <|
    thenDo 5 (exec_wordAdd (u := p) (v := 1) (by exact h.cursor) (by exact h.one) (by omega)) <|
    thenDo 3 (exec_loadFieldAt (a := q) (i := i.val) (by exact h.keys) rfl (by omega) (h.data i)) <|
    thenDo 1 (exec_loadFieldAt (a := z) (i := i.val) (by exact h.weights) rfl (by omega) (h.mass i))
      (exec_sub (x := a) (y := d i) (by exact h.target) rfl),
    ⟨h.one,rfl,h.keys,h.weights,rfl,h.zero,h.data,h.mass,ord.2,by omega,k,b⟩,rfl⟩


theorem Scanning.scan (h : Scanning x d w p q z xs a s) (nd : xs.Nodup)
    (pos : 0 < a) (enough : a ≤ ∑ i ∈ xs.toFinset, d i) :
    ∃ t, ExecWithin w untilWeight s t (9*xs.length+2) ∧
      t.regs 19 = .inr (Order.reach x d xs a).1 := by
  induction xs generalizing s p a with
  | nil => simp at enough; exact (pos.not_ge enough).elim
  | cons i xs ih =>
    obtain ⟨off,unique⟩ := List.nodup_cons.mp nd
    have test := (lt_eval w h.zero h.target).trans (show some (decide (0 < a)) = some true by simp [pos])
    obtain ⟨u,read,step,ans⟩ := h.visit_spec
    rw [Order.reach,List.length_cons]
    split
    next hit =>
      have stop := (lt_eval w step.zero step.target).trans
        (show some (decide (0 < a-d i)) = some false by simp [hit])
      have exit : ExecWithin w untilWeight u u 2 := .loop_exit stop
      exact ⟨u,(Cslib.Program.ExecWithin.loop_iter test read.within exit).mono (by omega),ans⟩
    next miss =>
      rw [List.toFinset_cons,Finset.sum_insert (by simpa using off)] at enough
      obtain ⟨t,tail,res⟩ := ih step unique (sub_pos.mpr (not_le.mp miss)) (by linarith)
      exact ⟨t,(Cslib.Program.ExecWithin.loop_iter test read.within tail).mono (by omega),res⟩

theorem Ranks.slice {π : Equiv.Perm (Fin n)} (ranks : Ranks p π s) :
    OutputsSlice s.mem p ((List.ofFn π).map (fun i => .inl i.val)) := by
  intro j hj
  have lt : j < n := by simpa using hj
  simpa using ranks.vertex ⟨j,lt⟩

end
end MatrixAlgorithms.Tournament
