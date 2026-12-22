import Algorithms.Laplacian.Solve.Refinement.LocalBuilder

namespace GraphAlgorithms.Refinement
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open MatrixAlgorithms.SparseFactor MatrixAlgorithms.Preconditioned
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {w n m p q u : ℕ} {s t : D}

variable (a : Problem)

def standalone : Block := .seq buildLocal query
def standaloneTime (n m bits : ℕ) := localTime n m+cost n m 0 bits

theorem local_size : resultPtr a (localData a) = pivotBase a+a.n := by
  rw [resultPtr,packed_length]
  simp [localData,pivotBase]
  omega

theorem standalone_spec (zero : s.regs 0 = .inl 0) (sys : OutputsSlice s.mem 0 (enc.encode a))
    (fit : room a (localData a) w) :
    ∃ t, ExecWithin w standalone s t (standaloneTime a.n a.m a.bits) ∧
      slice 17 vectorEnc w (List.ofFn (answer a (localData a))) t ∧
      OutputsSlice t.mem 0 (enc.encode a) ∧ OutputsSlice t.mem (cache a) (packed a (localData a)) := by
  have bound := fit.1
  rw [local_size] at bound
  obtain ⟨d,init,z,data,store,_⟩ := local_spec a zero sys (by omega : pivotBase a+a.n < 2^w)
  obtain ⟨t,run,result,input,saved,_⟩ := query_spec a (localData a) z data store fit
  exact ⟨_,init.seq run,result,input,saved⟩

def localEntry : Rep real 24 Problem := fun w a s =>
  s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 (enc.encode a) ∧ room a (localData a) w

theorem computes : Realizes standalone localEntry (slice 17 vectorEnc)
    (fun a => List.ofFn (answer a (localData a))) (fun a => standaloneTime a.n a.m a.bits)
    (fun s t => ∃ a, OutputsSlice s.mem 0 (enc.encode a) ∧ OutputsSlice t.mem 0 (enc.encode a) ∧
      OutputsSlice t.mem (cache a) (packed a (localData a))) := by
  rintro w a s ⟨zero,data,fit⟩
  obtain ⟨t,run,out,sys,store⟩ := standalone_spec a zero data fit
  exact ⟨_,run,out,a,data,sys,store⟩

def localVolume (a : Problem) := volume a.n a.m 0 a.bits

theorem local_bound : standaloneTime a.n a.m a.bits+1 ≤ 353*localVolume a := by
  have paid := cost_le a.n a.m 0 a.bits
  have le : a.n+a.m+1 ≤ volume a.n a.m 0 a.bits := by
    unfold volume; rw [Nat.succ_mul a.bits]; omega
  unfold standaloneTime localTime localVolume
  omega

theorem local_init (hw : Cslib.WordRAM.logWidth 9 (localVolume a) ≤ w) :
    localEntry w a (initial (enc.encode a)) :=
  ⟨rfl,initial_slice _,enough a (localData a) ((Nat.mul_le_mul_right _ (by decide : 8 ≤ 9)).trans hw)⟩

theorem standalone_work : UniformComputableInOLogWord enc vectorEnc
    (fun a => List.ofFn (answer a (localData a))) localVolume id :=
  computes.work (k := 9) (c := 353) (by decide) (by decide) (by decide)
    (fun a _ hw _ => local_init a hw) local_bound

theorem local_work {valid : Problem → Prop} {R : Problem → List ℝ → Prop}
    (spec : ∀ a, valid a → R a (List.ofFn (answer a (localData a)))) :
    UniformSearchComputableInOLogWord enc vectorEnc valid R localVolume id :=
  (computes.solves spec).work (k := 9) (c := 353) (by decide) (by decide) (by decide)
    (fun a _ _ hw _ => local_init a hw) (fun a _ => local_bound a)

end
end GraphAlgorithms.Refinement
