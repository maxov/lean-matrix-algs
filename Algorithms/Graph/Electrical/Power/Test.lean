import Algorithms.Graph.Electrical.Theory.Power.Basic
import Algorithms.Graph.Electrical.Work
import Algorithms.Machine.Memory.Scratch

namespace GraphAlgorithms.Electrical.Power
open MatrixAlgorithms MatrixAlgorithms.Kernel LapMatrix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section
variable {n m w p j k : ℕ} {s t : D} {G : Graph n m} {x y : Vec n}

def products : Block :=
  .seq (.op (.copy 2 14)) <| .seq (.op (.copy 4 12)) <| .seq (.op (.copy 5 12)) <|
  .seq dot <| .seq (.op (.alu .add 7 ![11,11])) <| .seq (.op (.copy 5 15)) dot

theorem products_spec (h : OutputRegs n m p s)
    (v : Holds s (p+1) y) (rhs : Holds s (COO.width m) x)
    (sep : LapMatrix.stop n m ≤ p) (room : mass p n m < 2^w) :
    ∃ t, ExecWithin w products s t (18*n+13) ∧ t.regs 2 = .inl n ∧
      t.regs 7 = .inr (dotProduct y y + dotProduct y y) ∧ t.regs 11 = .inr (dotProduct y x) := by
  unfold LapMatrix.stop at sep
  unfold mass flow at room
  have fit : n < 2^w := by omega
  let d := ((s.set 2 (.inl n)).set 4 (.inl (p+1))).set 5 (.inl (p+1))
  have hd : Bounds d n := ⟨h.one,rfl⟩
  obtain ⟨e,r,val,k,mem⟩ := dot_spec (x := y) (y := y) (p := p+1) (q := p+1)
    hd rfl rfl fit (by omega) (by omega) v v
  let f := (e.set 7 (.inr (dotProduct y y + dotProduct y y))).set 5 (.inl (COO.width m))
  have hf : Bounds f n := ⟨(k 1 (by decide)).trans hd.one,(k 2 (by decide)).trans hd.len⟩
  obtain ⟨t,l,cross,keep,_⟩ := dot_spec (x := y) (y := x) (p := p+1) (q := COO.width m)
    hf (k 4 (by decide)) rfl fit (by omega) (by omega)
    (fun i => (congrFun mem _).trans (v i)) (fun i => (congrFun mem _).trans (rhs i))
  have a := exec_copy (dst := 2) h.rows fit
  have b := exec_copy (s := s.set 2 (.inl n)) (dst := 4) (a := 12) h.volt
    (by omega : p+1 < 2^w)
  have c := exec_copy (s := (s.set 2 (.inl n)).set 4 (.inl (p+1))) (dst := 5) (a := 12)
    h.volt (by omega : p+1 < 2^w)
  have double := exec_add (dst := 7) (w := w) val val
  have right := exec_copy (s := e.set 7 (.inr (dotProduct y y + dotProduct y y))) (dst := 5)
    (a := 15) ((k 15 (by decide)).trans h.rhs) (by omega : COO.width m < 2^w)
  exact ⟨_,(a.within.seq (b.within.seq (c.within.seq
    (r.seq (double.within.seq (right.within.seq l)))))).mono (by omega),
    (keep 2 (by decide)).trans hf.len,keep 7 (by decide),cross⟩

def check : Block :=
  .seq (.op (.const 8 (.rational 0))) <|
    .branch (.test .lt ![8,7]) (.branch (.test .lt ![7,11]) .skip
      (.seq (.op (.const 21 (.word 1))) (.op (.const 23 (.word 0))))) .skip

theorem check_spec (one : 1 < 2^w) (flag : s.regs 21 = .inl 0) (limit : s.regs 23 = .inl k)
    (double : s.regs 7 = .inr (dotProduct y y + dotProduct y y))
    (cross : s.regs 11 = .inr (dotProduct y x)) (sol : (1+G.lap) *ᵥ y = x) :
    ∃ t, ExecWithin w check s t 6 ∧
      ((Good G y ∧ t.regs 21 = .inl 1 ∧ t.regs 23 = .inl 0) ∨
       (¬Good G y ∧ t.regs 21 = .inl 0 ∧ t.regs 23 = .inl k)) := by
  let d := s.set 8 (.inr 0)
  let v := dotProduct y y + dotProduct y y
  have a := lt_eval (K := ℝ) (s := d) (a := 8) (b := 7) (x := 0) (y := v) w rfl double
  have b := lt_eval (K := ℝ) (s := d) (a := 7) (b := 11) (x := v) (y := dotProduct y x) w double cross
  rw [good_iff G x y sol]
  by_cases pos : 0 < v
  case neg =>
    exact ⟨d,⟨3,by decide,exec_zero.seq (.branch_neg (a.trans (by simp [pos])) .skip)⟩,
      .inr ⟨fun h => pos h.1,flag,limit⟩⟩
  have yes := a.trans (show some (decide (0 < v)) = some true by simp [pos])
  by_cases lt : v < dotProduct y x
  · exact ⟨d,⟨3,by decide,exec_zero.seq (.branch_pos yes
      (.branch_pos (b.trans (by simp [lt])) .skip))⟩,.inr ⟨fun h => lt.not_ge h.2,flag,limit⟩⟩
  exact ⟨_,⟨6,le_rfl,exec_zero.seq (.branch_pos yes (.branch_neg (b.trans (by simp [lt]))
    ((exec_word one).seq (exec_word (Nat.two_pow_pos w)))))⟩,
    .inl ⟨⟨pos,le_of_not_gt lt⟩,rfl,rfl⟩⟩

end
end GraphAlgorithms.Electrical.Power
