import Algorithms.Laplacian.Solve.Refinement.SparseQuery

namespace GraphAlgorithms.Refinement
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open MatrixAlgorithms.SparseFactor MatrixAlgorithms.Preconditioned
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {w n m p q u : ℕ} {s t : D}

def volume (n m z bits : ℕ) := (bits+1)*(n+m+z+1)

theorem cost_le (n m z bits : ℕ) : cost n m z bits+1 ≤ 308*volume n m z bits := by
  have step : 4*stepCost n m z ≤ 308*(n+m+z+1) := by unfold stepCost; omega
  have paid := Nat.mul_le_mul_left bits step
  rw [← Nat.mul_assoc,Nat.mul_comm bits 4,Nat.mul_left_comm bits 308] at paid
  unfold cost volume
  rw [Nat.succ_mul bits,Nat.mul_add 308]
  omega

theorem resultPtr_eq (a : Problem) (f : Raw a.n a.n) :
    resultPtr a f = 3*a.m+3*a.n+3*f.ops.length+11 := by
  rw [resultPtr,packed_length]
  simp only [cache,number,LapMatrix.start,LapMatrix.rhs,Bool.false_eq_true,↓reduceIte,
    LapMatrix.stop,COO.width,COO.height,COO.weights,COO.columns]
  omega

theorem enough (a : Problem) (f : Raw a.n a.n)
    (hw : Cslib.WordRAM.logWidth 8 (volume a.n a.m f.ops.length a.bits) ≤ w) : room a f w := by
  have space := (space_of_width hw).2
  unfold volume at space
  rw [Nat.succ_mul a.bits,Nat.mul_add a.bits _ 1,Nat.mul_one] at space
  rw [room,resultPtr_eq]
  omega

def entry : Rep real 24 Given := fun w x s => s.regs 0 = .inl 0 ∧
  OutputsSlice s.mem 0 (supplied.encode x) ∧ room x.toProblem x.factor w

theorem time : Realizes query entry (slice 17 vectorEnc)
    (fun x => List.ofFn (answer x.toProblem x.factor))
    (fun x => cost x.n x.m x.factor.ops.length x.bits)
    (fun s t => ∃ x : Given, OutputsSlice s.mem 0 (supplied.encode x) ∧
      OutputsSlice t.mem 0 (supplied.encode x)) := by
  rintro w x s ⟨zero,data,fit⟩
  obtain ⟨sys,store⟩ := split_given x data
  obtain ⟨t,run,out,sys',store',_⟩ := query_spec x.toProblem x.factor zero sys store fit
  refine ⟨_,run,out,x,data,joinSlices (r := packed x.toProblem x.factor) sys' ?_⟩
  rw [size,zero_add]
  exact store'

def extent (x : Given) := volume x.n x.m x.factor.ops.length x.bits

theorem raw_work : UniformComputableInOLogWord supplied vectorEnc
    (fun x => List.ofFn (answer x.toProblem x.factor)) extent id :=
  time.work (k := 8) (c := 308) (by decide) (by decide) (by decide)
    (fun x _ hw _ => ⟨rfl,initial_slice _,enough _ _ hw⟩) (fun _ => cost_le ..)

theorem query_work {valid : Given → Prop} {R : Given → List ℝ → Prop}
    (spec : ∀ x, valid x → R x (List.ofFn (answer x.toProblem x.factor))) :
    UniformSearchComputableInOLogWord supplied vectorEnc valid R extent id :=
  (time.solves spec).work (k := 8) (c := 308) (by decide) (by decide) (by decide)
    (fun x _ _ hw _ => ⟨rfl,initial_slice _,enough _ _ hw⟩) (fun _ _ => cost_le ..)

/-- A builder need only return the standard cells, a size bound, and
its mathematical guarantee. No additional memory conversion is implicit. -/
theorem build_and_query {a : Problem} {builder : Block} {budget z : ℕ}
    {post : Factor a.n → Prop}
    (ready : ∃ t F, ExecWithin w builder s t budget ∧ t.regs 0 = .inl 0 ∧
      OutputsSlice t.mem 0 (enc.encode a) ∧ OutputsSlice t.mem (cache a) (packed a F.raw) ∧
      F.ops.length ≤ z ∧ room a F.raw w ∧ post F) :
    ∃ t F, ExecWithin w (.seq builder query) s t (budget+cost a.n a.m z a.bits) ∧
      post F ∧ slice 17 vectorEnc w (List.ofFn (SparseFactor.iterate F a.A a.b (4*a.bits))) t ∧
      OutputsSlice t.mem 0 (enc.encode a) ∧ OutputsSlice t.mem (cache a) (packed a F.raw) := by
  obtain ⟨d,F,start,zero,sys,store,le,fit,ok⟩ := ready
  obtain ⟨t,run,out,sys',store'⟩ := query_factor a F zero sys store fit
  refine ⟨_,_,start.seq (run.mono ?_),ok,out,sys',store'⟩
  unfold cost stepCost
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

end
end GraphAlgorithms.Refinement
