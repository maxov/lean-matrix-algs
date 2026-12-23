import Applications.Cut.Uniform.SparseTests.RAM.Step
import Applications.Cut.Uniform.SparseTests.RAM.PriceWork
import Applications.Cut.Uniform.Game.MedianBatch
import Algorithms.Matrix.Order.MedianTail

namespace UniformCut.SparseTests.RAM
open MatrixAlgorithms MatrixAlgorithms.Kernel Matrix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n m z w o : ℕ} {s t : D}

open Tournament

structure Batch extends Request where
  K : ℝ
  q : ℕ
  pos : 0 < q
  table : Dense.Mat m q

def Batch.payload (b : Batch) : Cells := .inr b.K :: enc.encode b.toRequest
def Batch.samples (b : Batch) : Dense.Table := ⟨b.m,b.q,b.table⟩

def batchEnc : ValueEncoding real Batch :=
  (encProd Dense.tableEnc Operator.cellsEnc).comap (fun b => (b.samples,b.payload)) (by
    rintro ⟨r,k,q,h,A⟩ ⟨s,k',q',h',B⟩ eq
    simp only [Batch.samples,Batch.payload,Prod.mk.injEq,List.cons.injEq,Sum.inr.injEq] at eq
    obtain ⟨mat,rfl,data⟩ := eq
    have := enc.injective data
    subst s
    have : q = q' := congrArg Dense.Table.n mat
    subst q'
    simp at mat
    rw [mat])

def Batch.size (b : Batch) := b.n+b.m+b.z+b.q+b.m*b.q+1
def Batch.next (b : Batch) := List.ofFn (b.a.next b.K b.x (medians b.table))
def Batch.cost (b : Batch) := medianTime b.m b.q+7*b.m+7*b.payload.length+10+
  (20*b.n+10*b.m+48*b.z+63)

theorem payload_length (b : Batch) : b.payload.length = b.n+b.m+2*b.z+6 := by
  change (.inr b.K :: (vectorEnc.encode (List.ofFn b.x) ++ b.a.raw)).length = _
  simp only [Stream.raw,List.length_cons,List.length_append]
  rw [vector_length,vector_length,index_length,index_length]
  omega

def fast : Block := .seq reduceRows step

theorem fast_time : Realizes fast
    (fun w b s => s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 (batchEnc.encode b) ∧
      (∀ v ∈ b.payload, admissible w v = true) ∧ Cslib.WordRAM.logWidth 9 b.size ≤ w)
    (slice 21 vectorEnc) Batch.next Batch.cost (fun s t => t.regs 0 = s.regs 0) := by
  rintro w b s ⟨zero,input,valid,hw⟩
  obtain ⟨wide,fit⟩ := space_of_width (show Cslib.WordRAM.logWidth 8 b.size ≤ w from
    le_trans (Nat.mul_le_mul_right _ (by decide : 8 ≤ 9)) hw)
  unfold Batch.size at fit
  obtain ⟨d,pre,zero',stored⟩ := reduceRows_spec (A := b.table) zero input valid b.pos
    (by unfold after; rw [payload_length]; omega)
  obtain ⟨t,run,out⟩ := step_spec (a := b.a) (x := b.x) (med := medians b.table) (K := b.K)
    zero' stored wide (by unfold last dest cols rows offset weightPtr; omega)
  exact ⟨_,pre.seq run.within,out,((Frame.saved run.within 0 (by decide)).trans zero').trans zero.symm⟩

theorem fast_start (b : Batch) (hw : Cslib.WordRAM.logWidth 9 b.size ≤ w) :
    (initial (batchEnc.encode b)).regs 0 = .inl 0 ∧
      OutputsSlice (initial (batchEnc.encode b)).mem 0 (batchEnc.encode b) ∧
      (∀ v ∈ b.payload, admissible w v = true) ∧ Cslib.WordRAM.logWidth 9 b.size ≤ w := by
  refine ⟨rfl,initial_slice _,?_,hw⟩
  intro v hv
  have size := (space_of_width (show Cslib.WordRAM.logWidth 8 b.size ≤ w from
    le_trans (Nat.mul_le_mul_right _ (by decide : 8 ≤ 9)) hw)).2
  unfold Batch.size at size
  change v ∈ .inr b.K :: (vectorEnc.encode (List.ofFn b.x) ++ b.a.raw) at hv
  rw [Stream.raw,vector_cells,vector_cells,index_cells,index_cells] at hv
  simp only [List.mem_cons,List.mem_append,List.mem_ofFn] at hv
  rcases hv with rfl|((rfl|⟨i,rfl⟩)|rfl|(rfl|⟨i,rfl⟩)|(rfl|⟨i,rfl⟩)|(rfl|⟨i,rfl⟩))
  all_goals first | rfl | apply decide_eq_true; omega

theorem fast_bound (b : Batch) :
    b.cost+1 = 27*b.n+49*b.m+62*b.z+59*(b.m*b.q)+19*(b.m*b.q*Nat.log 2 b.q)+131 := by
  rw [Batch.cost,payload_length,medianTime,sort_bound]
  ring

theorem fast_work : UniformComputableInOLogWord batchEnc vectorEnc Batch.next Batch.size
    (fun s => s*(1+Nat.log 2 s)) := by
  apply fast_time.work (k := 9) (c := 131) (by decide) (by decide) (by decide)
    (fun b _ hw _ => fast_start b hw)
  intro b
  rw [fast_bound]
  have le := Nat.mul_le_mul (show b.m*b.q ≤ b.size by unfold Batch.size; omega)
    (Nat.log_mono_right (b := 2) (show b.q ≤ b.size by unfold Batch.size; omega))
  have eq : b.size = b.n+b.m+b.z+b.q+b.m*b.q+1 := rfl
  ring_nf at le ⊢
  omega

end
end UniformCut.SparseTests.RAM
