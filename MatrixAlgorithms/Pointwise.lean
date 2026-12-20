import MatrixAlgorithms.VectorWork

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

def pointwise (f : ℝ → ℝ → ℝ) (a : PairInput) := List.ofFn fun i => f (a.x i) (a.y i)
def zipProgram (op : Block) : Block := .seq pairSetup (update (.seq (pair 4) op))

variable {op : Block} {b : ℕ} {f : ℝ → ℝ → ℝ}

theorem zip_time (h : Binary op f b) :
    Realizes (zipProgram op) (entry pairEnc) (slice 0 vectorEnc) (pointwise f)
      (fun a => a.n*(b+9)+8) vectorFrame := by
  rintro w a _ ⟨wide,fit,rfl⟩
  obtain ⟨d,start,⟨hs,right,y,room⟩,mem⟩ := pair_setup (a := a) rfl (initial_slice _) wide fit.1
  have := hs.room
  obtain ⟨t,run,_,data,keep,rest⟩ := zip_spec h hs.toBounds hs.left right hs.left (by decide)
    (by omega : 1+a.n ≤ 2^w) (by omega) (by omega) room (by omega) (by omega) hs.values y
  have same := (congrFun mem 0).symm.trans hs.length
  refine ⟨t,(start.seq run).within.mono ?_,vector_result ((keep 0 (by decide)).trans hs.zero)
    (by omega) ((rest _ (by omega)).trans hs.length) data, ?_⟩
  · dsimp
    rw [show 4+b+3+2 = b+9 by omega]
    omega
  intro n hn i hi
  have eq := Sum.inl.inj (hn.symm.trans same)
  exact (rest _ (by omega)).trans (congrFun mem i)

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

example (x y : ℝ) : ∃ t, ExecutesSlice (M := real) 8 ((zipProgram (checkedDiv 8 9 10)).program 0)
    (.initList (.inl 0) (pairEnc.encode ⟨2,![x,y],![0,2]⟩)) [.inl 2,.inr 0,.inr (y/2)] t ∧
      t ≤ 35 := by
  let a : PairInput := ⟨2,![x,y],![0,2]⟩
  have ok : entry pairEnc 8 a (initial (pairEnc.encode a)) := by
    refine ⟨le_rfl,⟨?_,?_⟩,rfl⟩
    · change 6 ≤ 2^8
      decide
    · change ∀ v ∈ ([.inl 2,.inr x,.inr y,.inl 2,.inr 0,.inr 2] : Cells), admissible 8 v = true
      simp [admissible]
  have run := (zip_time divide).executesSlice ok (by decide)
  have eq : pointwise (· / ·) a = [0,y/2] := by
    change [x/0,y/2] = _
    rw [div_zero]
  rw [eq] at run
  exact run

end Vector
end
end MatrixAlgorithms
