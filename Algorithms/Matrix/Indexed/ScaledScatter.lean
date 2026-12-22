import Algorithms.Matrix.Indexed.WeightedScatter
import Algorithms.Machine.Memory.Scratch

/-! Rescale an update stream and scatter to a fresh vector. The scalar
follows the destination length. Its address is reused for the output
after the scalar is loaded. -/
noncomputable section
namespace MatrixAlgorithms.Indexed
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
variable {w : ℕ} {s : D}

def scaledEnc := encProd updatesEnc encReal

def Updates.rescale (a : Updates) (c : ℝ) : Updates := { a with values := c • a.values }

def scaleValues : Block :=
  .seq scatterSetup <| .seq (.op (.load 7 4)) <| .seq (.op (.copy 4 6)) Kernel.scale

theorem updates_length (a : Updates) : (updatesEnc.encode a).length = dest a := by
  change (vectorEnc.encode (List.ofFn a.values) ++ (indexEnc.encode (indices a.index) ++
    [Sum.inl (β := ℝ) a.n])).length = _
  rw [List.length_append,List.length_append,vector_length,index_length]
  unfold dest; simp only [List.length_cons,List.length_nil]; omega

theorem scaleValues_spec (a : Updates) (c : ℝ) (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 (scaledEnc.encode (a,c))) (room : dest a < 2^w) :
    ∃ t, Exec w scaleValues s t (8*a.m+13) ∧ t.regs 0 = .inl 0 ∧
      OutputsSlice t.mem 0 (updatesEnc.encode (a.rescale c)) ∧ Outside s t 1 a.m := by
  obtain ⟨init,last⟩ := MatrixAlgorithms.split (l := updatesEnc.encode a)
    (r := [Sum.inr (α := ℕ) c]) stored
  rw [updates_length,zero_add,outputsSlice_cons] at last
  obtain ⟨left,right⟩ := MatrixAlgorithms.split (l := vectorEnc.encode (List.ofFn a.values))
    (r := indexEnc.encode (indices a.index) ++ [.inl a.n]) init
  obtain ⟨len,values⟩ := vector_slice.mp left
  obtain ⟨d,setup,h,base,v,_,_,mem⟩ := scatterSetup_spec zero len room
  have load := exec_read (dst := 7) base ((congrFun mem _).trans last.1) room rfl
  let e := d.set 7 (.inr c)
  have copy := exec_copy (s := e) (dst := 4) (a := 6) (n := 1) v
    (by unfold dest at room; omega : 1 < 2^w)
  let f := e.set 4 (.inl 1)
  unfold dest at room
  obtain ⟨t,run,_,out,_,fr⟩ := Kernel.scale_spec (s := f) (x := a.values) (c := c)
    (p := 1) ⟨h.one,h.len⟩ rfl rfl (by omega : a.m < 2^w) (by omega)
    (fun i => (congrFun mem _).trans (values i))
  have rest : Outside s t 1 a.m := fun i hi => (fr i hi).trans (congrFun mem _)
  have ex : Exec w scaleValues s t (8+(1+(1+(1+(a.m*8+2))))) :=
    setup.seq (load.seq (copy.seq run))
  rw [show 8+(1+(1+(1+(a.m*8+2)))) = 8*a.m+13 by omega] at ex
  refine ⟨t,ex,(Frame.saved ex.within 0 (by decide)).trans zero,?_,rest⟩
  change OutputsSlice t.mem 0 (vectorEnc.encode (List.ofFn (c • a.values)) ++
    (indexEnc.encode (indices a.index) ++ [.inl a.n]))
  apply joinSlices
  · exact vector_slice.mpr ⟨(rest _ (by omega)).trans len,out⟩
  rw [vector_length] at right ⊢
  exact fun i hi => (rest _ (by omega)).trans (right i hi)

def scaledScatter : Block := .seq scaleValues weighted

theorem scaledScatter_spec (a : Updates) (c : ℝ) (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 (scaledEnc.encode (a,c))) (room : dest a+a.n < 2^w) :
    ∃ t, Exec w scaledScatter s t (4*a.n+19*a.m+30) ∧
      slice 5 vectorEnc w (result (a.rescale c)) t ∧
      ∀ i, (i < 1 ∨ 1+a.m ≤ i) → (i < dest a ∨ dest a+a.n ≤ i) → t.mem i = s.mem i := by
  obtain ⟨d,run,z,data,fr⟩ := scaleValues_spec a c zero stored (by omega : dest a < 2^w)
  obtain ⟨t,scatter,out,rest⟩ := weighted_spec (a.rescale c) z data room
  refine ⟨t,?_,out,fun i h g => (rest i g).trans (fr i h)⟩
  rw [show 4*a.n+19*a.m+30 = 8*a.m+13+(4*a.n+11*a.m+17) by omega]
  exact run.seq scatter

def scaledResult (a : Updates × ℝ) := result (a.1.rescale a.2)

theorem scaled_fits (a : Updates) (c : ℝ) (hn : a.n < 2^w) (room : dest a < 2^w) :
    InputFits w (scaledEnc.encode (a,c)) := by
  change InputFits w (updatesEnc.encode a ++ [Sum.inr (α := ℕ) c])
  constructor
  · rw [List.length_append,updates_length]; exact room
  intro u hu
  change u ∈ (vectorEnc.encode (List.ofFn a.values) ++ (indexEnc.encode (indices a.index) ++
    [Sum.inl (β := ℝ) a.n])) ++ [Sum.inr (α := ℕ) c] at hu
  simp only [index_cells,vector_cells,List.mem_append,List.mem_cons,List.mem_ofFn,List.not_mem_nil,
    or_false] at hu
  have hm : a.m < 2^w := by unfold dest at room; omega
  rcases hu with ((rfl|⟨i,rfl⟩)|(rfl|⟨i,rfl⟩)|rfl)|rfl
  · exact decide_eq_true hm
  · rfl
  · exact decide_eq_true hm
  · exact decide_eq_true ((a.index i).isLt.trans hn)
  · exact decide_eq_true hn
  · rfl

theorem scaledScatter_time : Realizes scaledScatter
    (fun w a s => entry scaledEnc w a s ∧ dest a.1+a.1.n < 2^w)
    (slice 5 vectorEnc) scaledResult (fun a => 4*a.1.n+19*a.1.m+30)
    (fun s t => ∃ a, OutputsSlice s.mem 0 (scaledEnc.encode a) ∧
      ∀ i, (i < 1 ∨ 1+a.1.m ≤ i) → (i < dest a.1 ∨ dest a.1+a.1.n ≤ i) → t.mem i = s.mem i) := by
  rintro w ⟨a,c⟩ _ ⟨⟨_,_,rfl⟩,room⟩
  obtain ⟨t,run,out,rest⟩ := scaledScatter_spec a c rfl (initial_slice _) room
  exact ⟨t,run.within,out,(a,c),initial_slice _,rest⟩

theorem scaledScatter_work : UniformComputableInOLogWord scaledEnc vectorEnc scaledResult
    (fun a => a.1.m+a.1.n) (· + 1) := by
  apply scaledScatter_time.work (k := 8) (c := 31) (by decide) (by decide) (by decide) _
    (fun _ => by omega)
  intro a w hw fit
  obtain ⟨wide,room⟩ := space_of_width hw
  exact ⟨⟨wide,fit,rfl⟩,by unfold dest; omega⟩

end MatrixAlgorithms.Indexed
