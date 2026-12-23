import Algorithms.Matrix.Vector.Total
import Algorithms.Matrix.Core.Copy

/-! Divide a vector by the sum of its entries, using the total field
convention when the sum is zero. Trailing arguments remain in place. -/
namespace MatrixAlgorithms.Vector
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section
variable {n w : ℕ} {s : D} {x : Vec n}

def normalizeAt : Block :=
  .seq Kernel.sum <| .seq (.op (.const 7 (.rational 1))) <|
    .seq (checkedDiv 7 11 10) scale

theorem normalizeAt_spec {d : D} {p : ℕ} (h : Bounds d n) (base : d.regs 4 = .inl p)
    (size : n < 2^w) (fit : p+n ≤ 2^w) (data : Holds d p x) :
    ∃ t, ExecWithin w normalizeAt d t (14*n+12) ∧ t.regs 0 = d.regs 0 ∧
      Holds t p (normalized x) ∧ Outside d t p n := by
  obtain ⟨e,run,total,k,old⟩ := sum_spec h base (by omega : n < 2^w) (by omega) data
  obtain ⟨f,div,inv,_,frame⟩ := checkedDiv_spec (s := e.set 7 (.inr 1))
    (a := 7) (b := 11) (flag := 10) (x := 1) (y := ∑ j, x j) w rfl total (by decide) (by decide)
  have hd : Bounds f n := ⟨(frame.reg 1 (by decide)).trans ((k 1 (by decide)).trans h.one),
    (frame.reg 2 (by decide)).trans ((k 2 (by decide)).trans h.len)⟩
  have addr : f.regs 4 = .inl p :=
    (frame.reg 4 (by decide)).trans ((k 4 (by decide)).trans base)
  have before : f.mem = d.mem := frame.mem_eq.trans old
  obtain ⟨t,pass,_,out,keep,rest⟩ := Kernel.scale_spec (x := x) hd addr inv (by omega : n < 2^w)
    (by omega) (fun i => (congrFun before _).trans (data i))
  refine ⟨_,(run.seq (exec_one.seq (div.seq pass)).within).mono (by omega),
    (keep 0 (by decide)).trans ((frame.reg 0 (by decide)).trans (k 0 (by decide))),?_,
    fun j hj => (rest j hj).trans (congrFun before j)⟩
  intro i
  simpa [normalized,div_eq_mul_inv,mul_comm] using out i

def normalize : Block := .seq singleSetup normalizeAt

theorem normalize_spec (zero : s.regs 0 = .inl 0)
    (input : OutputsSlice s.mem 0 (vectorEnc.encode (List.ofFn x)))
    (wide : 8 ≤ w) (fit : n+1 ≤ 2^w) :
    ∃ t, ExecWithin w normalize s t (14*n+15) ∧ t.regs 0 = .inl 0 ∧
      OutputsSlice t.mem 0 (vectorEnc.encode (List.ofFn (normalized x))) ∧
      Outside s t 1 n := by
  obtain ⟨d,start,h,base,z,data,mem⟩ := single_spec zero input wide fit
  obtain ⟨t,run,keep,out,rest⟩ := normalizeAt_spec h base (by omega : n < 2^w) (by omega) data
  have low : Outside s t 1 n := fun j hj => (rest j hj).trans (congrFun mem j)
  exact ⟨_,(start.within.seq run).mono (by omega),keep.trans z,
    vector_slice.mpr ⟨(low 0 (by omega)).trans (vector_slice.mp input).1,out⟩,low⟩

end
end MatrixAlgorithms.Vector
