import Algorithms.Graph.Basic.Theory.Units
import Computation.RAM.AccessSet
import Algorithms.Graph.Incidence.Degree
import Algorithms.Matrix.Vector.Nonzero
import Algorithms.Matrix.Workspace.Payload
import Algorithms.Matrix.Workspace.Fit

/-! Normalize the weights of a graph in place. The original numbering
is preserved, and the scale is appended after the vertex count. -/
noncomputable section
namespace GraphAlgorithms
open MatrixAlgorithms MatrixAlgorithms.Order MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic

variable {n m w : ℕ} {s : D}

namespace Edges

def normalizeWeights : Block :=
  .seq COO.locate <| .seq (.op (.copy 4 6)) <| .seq unitScale (storeAt 12 10 14 1)

def unitEnc := encProd graphEnc encReal

theorem graph_fits (G : Graph n m) (hn : n < 2^w) (room : COO.width m ≤ 2^w) :
    InputFits w (graphEnc.encode ⟨n,m,G⟩) := by
  have hm : m < 2^w := by unfold COO.width COO.height at room; omega
  change InputFits w (G.cells ++ [Sum.inl (β := ℝ) n])
  refine ⟨?_,?_⟩
  · rw [List.length_append,Graph.cells_length]
    unfold COO.width COO.height COO.weights COO.columns at room
    simp; omega
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact Workspace.triples_valid G.coords hn hn hm x h
  obtain rfl := List.mem_singleton.mp h
  exact decide_eq_true hn

/-- Pointers and values that remain available for a subsequent weight scan. -/
structure Normalized (G : Graph n m) (t : D) : Prop extends Bounds t m where
  zero : t.regs 0 = .inl 0
  base : t.regs 6 = .inl (COO.weights m)
  height : t.regs 14 = .inl (COO.height m)
  values : Holds t (COO.weights m) G.inUnits.weight

theorem normalizeWeights_state (G : Graph n m) (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 (graphEnc.encode ⟨n,m,G⟩))
    (hn : n < 2^w) (room : COO.width m < 2^w) :
    ∃ t, ExecWithin w normalizeWeights s t (21*m+27) ∧
      slice 0 unitEnc w (⟨n,m,G.inUnits⟩,G.unitWeight) t ∧
      Outside s t (COO.weights m) (m+2) ∧
      Writes w normalizeWeights s (COO.weights m) (m+2) ∧ Normalized G t := by
  obtain ⟨triples,num⟩ := MatrixAlgorithms.split (l := COO.triplesEnc.encode G.coords.triples)
    (r := [Sum.inl (β := ℝ) n]) stored
  obtain ⟨len,mat⟩ := COO.unpack_arrays (A := G.coords) triples
  simp only [zero_add] at mat
  rw [zero_add,COO.triples_length,outputsSlice_cons] at num
  have space := room
  unfold COO.width COO.height at space
  obtain ⟨d,loc,h,mem⟩ := COO.locate_spec zero len room
  have set := exec_copy (dst := 4) h.val (by omega : COO.weights m < 2^w)
  let e := d.set 4 (.inl (COO.weights m))
  obtain ⟨u,scale,unit,out,fr,writing⟩ := unitScale_spec (s := e) (x := G.weight)
    ⟨h.one,h.len⟩ (p := COO.weights m) rfl (by omega : m < 2^w) (by omega)
    (fun i => (congrFun mem _).trans (mat.weight i))
  have endAt := (Frame.saved scale 14 (by decide)).trans h.h
  have one := (Frame.saved scale 1 (by decide)).trans h.one
  have z := (Frame.saved scale 0 (by decide)).trans h.zero
  have save := exec_storeFieldAt (tmp := 10) endAt one room (by decide : (12 : Reg) ≠ 10) unit
  let t := (u.set 10 (.inl (COO.width m))).write (COO.width m) (.inr G.unitWeight)
  have restore (j : ℕ) (hj : j < COO.weights m ∨ COO.weights m+m ≤ j)
      (ne : j ≠ COO.width m) : t.mem j = s.mem j :=
    (Function.update_of_ne ne _ _).trans ((fr _ hj).trans (congrFun mem _))
  have values : Holds t (COO.weights m) G.inUnits.weight := fun j =>
    (Function.update_of_ne (by unfold COO.width COO.height; omega :
      COO.weights m+j.val ≠ COO.width m) _ _).trans (out j)
  have writes : Writes w normalizeWeights s (COO.weights m) (m+2) := by
    refine AtOps.seq loc.within (WritesIn.read (by decide)) <|
      AtOps.seq set.within (WritesIn.read rfl) <|
      AtOps.seq scale (WritesIn.mono writing ?_) (writesAt endAt one room ?_)
    · intro i hi
      simp only [Set.mem_Ico] at hi ⊢
      omega
    · simp only [Set.mem_Ico, COO.height]
      omega
  have state : Normalized G t := ⟨⟨one,(Frame.saved scale 2 (by decide)).trans h.len⟩,
    z,(Frame.saved scale 6 (by decide)).trans h.val,endAt,values⟩
  refine ⟨t,(loc.within.seq (set.within.seq (scale.seq save.within))).mono (by omega),
    ⟨0,z,Nat.two_pow_pos _,?_,?_,?_⟩,fun j hj => restore j (by omega)
      (by unfold COO.width COO.height; omega),writes,state⟩
  · change 0+((G.inUnits.cells ++ [Sum.inl (β := ℝ) n]) ++ [Sum.inr (α := ℕ) G.unitWeight]).length ≤ _
    rw [List.length_append,List.length_append,Graph.cells_length]
    unfold COO.width COO.height COO.weights COO.columns at room
    simp; omega
  · change OutputsSlice t.mem 0 ((G.inUnits.cells ++ [Sum.inl (β := ℝ) n]) ++ [Sum.inr (α := ℕ) G.unitWeight])
    rw [List.append_assoc]
    apply joinSlices
    · rw [Workspace.pattern_fields] at triples
      obtain ⟨pref,_⟩ := splitCells triples
      rw [Graph.cells,Workspace.pattern_fields]
      apply joinSlices
      · apply Record.keepSlice pref
        intro j _ hi
        rw [Workspace.pattern_length,zero_add] at hi
        exact restore _ (.inl hi) (by unfold COO.width COO.height; omega)
      rw [Workspace.pattern_length,zero_add]
      intro j hj
      rw [Workspace.fields,List.length_ofFn] at hj
      simpa [Workspace.fields,Graph.coords] using values ⟨j,hj⟩
    rw [Graph.cells,COO.triples_length,zero_add]
    apply outputsSlice_cons.mpr
    refine ⟨(restore (COO.height m) (.inr le_rfl) (by unfold COO.width; omega)).trans num.1,?_⟩
    apply outputsSlice_cons.mpr
    exact ⟨Function.update_self ..,by simp [OutputsSlice]⟩
  change Record.Valid w ((G.inUnits.cells ++ [Sum.inl (β := ℝ) n]) ++ [Sum.inr (α := ℕ) G.unitWeight])
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact (graph_fits G.inUnits hn room.le).2 x h
  obtain rfl := List.mem_singleton.mp h
  rfl

theorem normalizeWeights_spec (G : Graph n m) (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 (graphEnc.encode ⟨n,m,G⟩))
    (hn : n < 2^w) (room : COO.width m < 2^w) :
    ∃ t, ExecWithin w normalizeWeights s t (21*m+27) ∧
      slice 0 unitEnc w (⟨n,m,G.inUnits⟩,G.unitWeight) t ∧
      Outside s t (COO.weights m) (m+2) := by
  obtain ⟨t,run,out,rest,_⟩ := normalizeWeights_state G zero stored hn room
  exact ⟨t,run,out,rest⟩

def inUnits (a : Input) : Input × ℝ := (⟨a.n,a.m,a.G.inUnits⟩,a.G.unitWeight)

theorem normalize_time : Realizes normalizeWeights ready (slice 0 unitEnc)
    inUnits (fun a => 21*a.m+27)
    (fun s t => ∃ a, OutputsSlice s.mem 0 (graphEnc.encode a) ∧
      Outside s t (COO.weights a.m) (a.m+2)) := by
  rintro w a _ ⟨⟨_,_,rfl⟩,room⟩
  obtain ⟨t,run,out,rest⟩ := normalizeWeights_spec a.G rfl (initial_slice _)
    (by omega : a.n < 2^w) (by omega)
  exact ⟨_,run,out,a,initial_slice _,rest⟩

theorem normalize_work : UniformComputableInOLogWord graphEnc unitEnc inUnits
    (fun a => a.n+a.m) (· + 1) := by
  apply normalize_time.work (k := 8) (c := 28) (by decide) (by decide) (by decide) _ (by
    intro a; omega)
  intro a w hw fit
  obtain ⟨wide,room⟩ := space_of_width hw
  exact ⟨⟨wide,fit,rfl⟩,by unfold COO.width COO.height COO.weights COO.columns; omega⟩

end Edges
end GraphAlgorithms
