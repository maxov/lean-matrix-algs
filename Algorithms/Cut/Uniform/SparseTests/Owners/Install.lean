import Algorithms.Cut.Uniform.SparseTests.Owners.Work
import Algorithms.Graph.Incidence.Unit
import Algorithms.Machine.Algebraic.CopySlice
import Algorithms.Machine.Record.Build

/-! Supply the owner packer with endpoint columns from a graph in
live memory and the group count returned by the numbering scan. -/
noncomputable section
namespace UniformCut.SparseTests.Owners
open MatrixAlgorithms Kernel GraphAlgorithms RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m q k w b : ℕ} {s : D} (G : GraphAlgorithms.Graph n m)
    (f : Fin k → Fin n → Option (Fin q))

def input : Input := ⟨n,m,k,q,G.src,G.dst,f⟩

def copyEnds : Tabulate 24 := ⟨3,4,1,0,9,8,by decide,by decide⟩

def header (m k b : ℕ) : Block :=
  .seq (.op (.const 0 (.word 0))) <| .seq (.op (.const 4 (.word (fields m)))) <|
  .seq (.op (.const 5 (.word b))) (.op (.const 16 (.word k)))

def install (m k b : ℕ) : Block :=
  .seq (header m k b) <| .seq (copyEnds.copy 5) (Record.emit 4 1 [15,13,16,2])

private def fixed (i : Reg) := i ≠ 3 ∧ i ≠ 8 ∧ i ≠ 9
private instance (i : Reg) : Decidable (fixed i) := by unfold fixed; infer_instance

theorem install_spec (orig : OutputsSlice s.mem b (Edges.graphEnc.encode ⟨n,m,G⟩))
    (labels : Indices s (table m) (flat f)) (one : s.regs 1 = .inl 1)
    (num : s.regs 13 = .inl q) (dim : s.regs 15 = .inl n) (len : s.regs 2 = .inl (k*n))
    (space : Space n m k q w) (safe : table m ≤ b) (room : b+COO.width m ≤ 2^w) :
    ∃ t, ExecWithin w (install m k b) s t (7*fields m+15) ∧
      t.regs 0 = .inl 0 ∧ OutputsSlice t.mem 0 (enc.encode (input G f)) ∧
      ∀ j, table m ≤ j → t.mem j = s.mem j := by
  let cols := indexEnc.encode (indices G.src) ++ indexEnc.encode (indices G.dst)
  let tail := vectorEnc.encode (List.ofFn G.weight) ++ [Sum.inl (β := ℝ) n]
  have shape : Edges.graphEnc.encode ⟨n,m,G⟩ = cols ++ tail := by
    change (_ ++ (_ ++ vectorEnc.encode (List.ofFn G.weight))) ++ [_] = _
    simp only [cols,tail,List.append_assoc]
    rfl
  have length : cols.length = fields m := by
    unfold cols fields COO.columns
    rw [List.length_append,index_length G.src,index_length G.dst]
    omega
  rw [shape] at orig
  have valid := (Edges.graph_fits G space.dim (by omega : COO.width m ≤ 2^w)).2
  rw [shape] at valid
  have le := space.room
  unfold limit columns start at le
  have fit : fields m+4 < 2^w := by unfold table at le; omega
  have wide : k < 2^w := by have := space.width; omega
  have endAt : b+fields m ≤ 2^w := by
    unfold fields COO.width COO.height COO.weights at *
    omega
  let a := (((s.set 0 (.inl 0)).set 4 (.inl (fields m))).set 5 (.inl b)).set 16 (.inl k)
  have boot : Exec w (header m k b) s a 4 :=
    thenDo 3 (exec_word (Nat.two_pow_pos w)) <| thenDo 2 (exec_word (by omega : fields m < 2^w)) <|
    thenDo 1 (exec_word (by unfold table at safe; unfold COO.width at room; omega : b < 2^w))
      (exec_word wide)
  obtain ⟨d,run,_,ends,regs,rest⟩ := copyEnds.copySlice (s := a) (src := 5) fixed
    (by decide) (by decide) (by decide) (by decide) one (n := fields m) (p := 0) (q := b)
    rfl rfl rfl (by omega) (by omega) endAt (.inr (by omega)) length (splitCells orig).1
    (fun v hv => valid v (List.mem_append_left _ hv))
  have hdr : [15,13,16,2].map d.regs = [.inl n,.inl q,.inl k,.inl (k*n)] := by
    simp only [List.map_cons,List.map_nil,regs 15 (by decide),regs 13 (by decide),
      regs 16 (by decide),regs 2 (by decide)]
    exact congrArg₂ List.cons dim (congrArg₂ List.cons num (congrArg (List.cons _) (congrArg List.singleton len)))
  obtain ⟨t,emit,_,words,keep,mem⟩ := Record.emit_spec [15,13,16,2] (ptr := 4) (one := 1)
    (p := fields m) (regs 4 (by decide)) ((regs 1 (by decide)).trans one)
    (by decide) (by decide) fit hdr (by
      intro v hv
      have := space.tests
      simp at hv
      rcases hv with rfl|rfl|rfl|rfl <;> apply decide_eq_true <;> have := space.dim <;> omega)
  have frame (j) (hj : table m ≤ j) : t.mem j = s.mem j :=
    (mem j (.inr hj)).trans (rest j (by unfold table at hj; omega))
  refine ⟨t,?_,(keep 0 (by decide)).trans (regs 0 (by decide)),?_,frame⟩
  · exact (boot.within.seq (run.within.seq emit.within)).mono (by simp; omega)
  · have shape' : enc.encode (input G f) = cols ++
        ([.inl n,.inl q,.inl k] ++ indexEnc.encode (indices (flat f))) := by
      change _ ++ (_ ++ ([_] ++ ([_] ++ ([_] ++ _)))) = _
      simp only [cols,input,List.append_assoc,List.cons_append,List.nil_append]
    rw [shape']
    apply joinSlices (Record.keepSlice ends (fun i _ hi => mem i (.inl (by rw [length,zero_add] at hi; exact hi))))
    rw [length,zero_add]
    simp only [List.cons_append,List.nil_append,outputsSlice_cons]
    exact ⟨words.1,words.2.1,words.2.2.1,index_slice.mpr ⟨words.2.2.2.1,
      fun i => (frame _ (by unfold table; omega)).trans (labels i)⟩⟩

end UniformCut.SparseTests.Owners
