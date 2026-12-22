import Algorithms.Matrix.Vector.Arithmetic

/-! Coordinatewise operations on pairs of vectors. Division uses an explicit
zero test to implement Mathlib's total operation on all inputs. -/
namespace MatrixAlgorithms
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section
namespace Kernel

theorem subtract : Binary (.op (.alu .sub 8 ![8,9])) (· - ·) 1 :=
  binary_one rfl (fun _ _ _ _ ha hb => exec_sub ha hb)

theorem divide : Binary (checkedDiv 8 9 10) (· / ·) 4 := by
  refine ⟨rfl,?_⟩
  intro w d u v hu hv
  obtain ⟨e,run,value,_,frame⟩ := checkedDiv_spec (flag := 10) w hu hv (by decide) (by decide)
  exact ⟨e,run,value,frame⟩

theorem smaller : Binary (takeMin 8 9) min 2 := by
  refine ⟨rfl,?_⟩
  intro w d u v hu hv
  obtain ⟨e,run,value,frame⟩ := takeMin_spec w hu hv
  exact ⟨e,run,value,frame.mono (by simp) le_rfl⟩

theorem larger : Binary (takeMax 8 9) max 2 := by
  refine ⟨rfl,?_⟩
  intro w d u v hu hv
  obtain ⟨e,run,value,frame⟩ := takeMax_spec w hu hv
  exact ⟨e,run,value,frame.mono (by simp) le_rfl⟩

end Kernel

namespace Vector

def zipProgram (op : Block) : Block := .seq pairSetup (update (.seq (pair 4) op))

variable {op : Block} {b : ℕ} {f : ℝ → ℝ → ℝ}

theorem zip_time (h : Binary op f b) :
    Realizes (zipProgram op) (entry pairEnc) (slice 0 vectorEnc) (pointwise f)
      (fun a => a.n*(b+9)+8) vectorFrame := by
  rintro w a _ ⟨wide,fit,rfl⟩
  obtain ⟨d,start,ready,mem⟩ := pair_setup (a := a) rfl (initial_slice _) wide fit.1
  obtain ⟨t,run,_,out,rest⟩ := zip_step h ready
  refine ⟨t,(start.seq run).within.mono (by dsimp; omega),out,?_⟩
  intro n hn i hi
  exact (rest n ((congrFun mem 0).trans hn) i hi).trans (congrFun mem i)

theorem zip_work (h : Binary op f b) (pc : (zipProgram op).size < 2^8) :
    RealComputableInO (pointwise f) (· + 1) PairInput.n := by
  apply (zip_time h).work (k := 8) (c := b+9) (by decide) pc (by omega) (entry_init pairEnc _)
  intro a
  rw [Nat.mul_add (b+9), Nat.mul_comm a.n, Nat.mul_one]
  omega

theorem sub_work : RealComputableInO (pointwise (· - ·)) (· + 1) PairInput.n :=
  zip_work subtract (by decide)

theorem div_work : RealComputableInO (pointwise (· / ·)) (· + 1) PairInput.n :=
  zip_work divide (by decide)

theorem min_work : RealComputableInO (pointwise min) (· + 1) PairInput.n :=
  zip_work smaller (by decide)

theorem max_work : RealComputableInO (pointwise max) (· + 1) PairInput.n :=
  zip_work larger (by decide)

end Vector
end
end MatrixAlgorithms
