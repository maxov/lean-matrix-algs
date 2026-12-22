import Algorithms.Solvers.ProjectedGradient.Projection
import Algorithms.Matrix.Vector.Reduction
import Algorithms.Solvers.ProjectedGradient.StepCount
import Algorithms.Machine.Memory.Scratch

/-!
# Computing the step size and iteration count

The matrix solver's pointer setup leaves the first free cell immediately below
the image buffer. The accuracy input occupies this cell. Read the box diameter
with the same scalar reduction used for comparing vectors in Freivalds' test.
-/
namespace MatrixAlgorithms.Projected
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel Operator
noncomputable section

variable {n w p q : ℕ} {s : D} {L ε : ℝ} (C : Box n)

def locateBox : Block :=
  .seq (.op (.copy 2 14)) <| .seq (.op (.alu .wordAdd 5 ![19,1])) <|
    .seq (.op (.alu .wordAdd 4 ![5,2])) (.op (.alu .wordAdd 4 ![4,1]))

def measure : Block := .seq locateBox Vector.differenceSquared.call

theorem measure_spec (h : Header s n) (ptr : s.regs 19 = .inl p)
    (data : OutputsSlice s.mem p C.cells) (room : p+C.cells.length < 2^w) :
    ∃ t, ExecWithin w measure s t (10*n+8) ∧ t.regs 11 = .inr C.diameterSq ∧
      Preserves s t ∧ t.mem = s.mem := by
  rw [Box.length] at room
  obtain ⟨lo,hi⟩ := MatrixAlgorithms.split data
  rw [vector_length,show p+(n+1) = p+1+n by omega] at hi
  let d := (((s.set 2 (.inl n)).set 5 (.inl (p+1))).set 4 (.inl (p+1+n))).set 4 (.inl (p+1+n+1))
  have start : Exec w locateBox s d 4 := by
    unfold locateBox
    exact thenDo 3 (exec_copy h.rows (by omega)) <|
      thenDo 2 (exec_wordAdd (u := p) (v := 1) ptr h.one (by omega)) <|
      thenDo 1 (exec_wordAdd (u := p+1) (v := n) rfl rfl (by omega))
        (exec_wordAdd (u := p+1+n) (v := 1) rfl h.one (by omega))
  obtain ⟨t,run,out,_,mem⟩ := Vector.differenceSquared.sum_call
    (a := ⟨n,C.upper,C.lower⟩) (s := d) (w := w) (p := p+1+n+1) (q := p+1)
    ⟨h.one,rfl⟩ rfl rfl (by change n < 2^w; omega) (by change p+1+n+1+n ≤ _; omega)
    (by change p+1+n ≤ _; omega) (vector_slice.mp hi).2 (vector_slice.mp lo).2
  have full := start.within.seq run
  exact ⟨t,full.mono (by change 4+(10*n+4) ≤ _; omega),out,preserves full rfl,mem⟩

def parameters : Block :=
  .seq (.op (.alu .wordSub 3 ![21,1])) <| .seq (.op (.load 3 3)) <|
  .seq (.op (.const 6 (.rational 0))) <| .seq (.op (.const 7 (.rational 1))) <|
  .seq (.op (.alu .add 8 ![7,7])) <| .seq (.op (.alu .div 8 ![15,8])) <|
  .seq (.op (.alu .mul 8 ![8,11])) <| .seq (.op (.alu .div 11 ![8,3]))
    (.op (.alu .div 15 ![7,15]))

theorem parameters_spec {d : ℝ} (hp : 0 < L) (he : 0 < ε)
    (one : s.regs 1 = .inl 1) (ptr : s.regs 21 = .inl (q+1)) (tol : s.mem q = .inr ε)
    (rate : s.regs 15 = .inr L) (dist : s.regs 11 = .inr d) (fit : q+1 < 2^w) :
    ∃ t, Exec w parameters s t 9 ∧ t.regs 6 = .inr 0 ∧ t.regs 7 = .inr 1 ∧
      t.regs 11 = .inr (L/2 * d / ε) ∧ t.regs 15 = .inr (1/L) := by
  unfold parameters
  rw [show (2 : ℝ) = 1+1 by norm_num]
  refine ⟨_,thenDo 8 (exec_wordSub ptr one fit (by omega)) <|
    thenDo 7 (exec_read (a := q) (v := .inr ε) rfl tol (by omega) rfl) <|
    thenDo 6 exec_zero <| thenDo 5 exec_one <|
    thenDo 4 (exec_add (x := 1) (y := 1) rfl rfl) <|
    thenDo 3 (exec_div (x := L) (y := 1+1) rate rfl (by norm_num)) <|
    thenDo 2 (exec_mul (x := L/(1+1)) (y := d) rfl dist) <|
    thenDo 1 (exec_div (x := L/(1+1)*d) (y := ε) rfl rfl he.ne')
      (exec_div (x := 1) (y := L) rfl rate hp.ne'),rfl,rfl,rfl,rfl⟩

def schedule : Block := .seq measure (.seq parameters stepCount)

theorem schedule_spec (hp : 0 < L) (he : 0 < ε) (h : Header s n)
    (ptr : s.regs 19 = .inl p) (data : OutputsSlice s.mem p C.cells) (room : p+C.cells.length < 2^w)
    (next : s.regs 21 = .inl (q+1)) (tol : s.mem q = .inr ε) (fit : q+1 < 2^w)
    (rate : s.regs 15 = .inr L) (idx : s.regs 16 = .inl 0) (count : C.steps L ε < 2^w) :
    ∃ t, ExecWithin w schedule s t (10*n+4*C.steps L ε+16) ∧
      t.regs 15 = .inr (1/L) ∧ t.regs 16 = .inl (C.steps L ε) ∧
      Frame {i | 2 ≤ i.val ∧ i ≠ 14 ∧ i.val ≤ 16} ∅ s t := by
  obtain ⟨d,run,dist,save,mem⟩ := measure_spec C h ptr data room
  obtain ⟨e,arithmetic,zero,unit,limit,eta⟩ := parameters_spec hp he
    ((save 1 (by decide)).trans h.one) ((save 21 (by decide)).trans next)
    ((congrFun mem _).trans tol) ((save 15 (by decide)).trans rate) dist fit
  obtain ⟨t,loop,out,fr⟩ := stepCount_spec count
    ((Frame.saved arithmetic.within 1 (by decide)).trans ((save 1 (by decide)).trans h.one))
    unit limit ((Frame.saved arithmetic.within 16 (by decide)).trans ((save 16 (by decide)).trans idx)) zero
  have full := run.seq (arithmetic.seq loop).within
  exact ⟨t,full.mono (by unfold Box.steps; omega),(fr.reg 15 (by decide)).trans eta,out,
    Frame.scratch full _ rfl⟩

end
end MatrixAlgorithms.Projected
