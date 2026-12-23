import Algorithms.Graph.Incidence.Degree
import Algorithms.Matrix.Workspace.Payload

/-! Locate and replace just the weights of an encoded graph. A caller
can use the rest of memory for auxiliary results. -/
noncomputable section
namespace GraphAlgorithms.Edges
open MatrixAlgorithms MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {n m w : ℕ} {s t : D} {G H : Graph n m}

def locateGraph : Block := .seq COO.locate (.op (.load 17 14))

theorem locateGraph_spec (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 (graphEnc.encode ⟨n,m,G⟩))
    (hn : n < 2^w) (room : COO.width m < 2^w) :
    ∃ d, Exec w locateGraph s d 11 ∧ COO.Located d m ∧ d.regs 17 = .inl n ∧
      Holds d (COO.weights m) G.weight ∧ d.mem = s.mem := by
  obtain ⟨triples,num⟩ := MatrixAlgorithms.split (l := COO.triplesEnc.encode G.coords.triples)
    (r := [Sum.inl (β := ℝ) n]) stored
  obtain ⟨len,mat⟩ := COO.unpack_arrays (A := G.coords) triples
  simp only [zero_add] at mat
  rw [zero_add,COO.triples_length,outputsSlice_cons] at num
  obtain ⟨d,loc,h,mem⟩ := COO.locate_spec zero len room
  have read := exec_read (dst := 17) h.h ((congrFun mem _).trans num.1)
    (by unfold COO.width at room; omega : COO.height m < 2^w) (decide_eq_true hn)
  exact ⟨_,loc.seq read,⟨⟨h.one,h.len⟩,h.zero,h.row,h.col,h.val,h.h,h.w⟩,rfl,
    fun j => (congrFun mem _).trans (mat.weight j),mem⟩

theorem replace_weights (stored : OutputsSlice s.mem 0 (graphEnc.encode ⟨n,m,G⟩))
    (src : G.src = H.src) (dst : G.dst = H.dst)
    (weights : Holds t (COO.weights m) H.weight)
    (before : ∀ a < COO.weights m, t.mem a = s.mem a)
    (last : t.mem (COO.height m) = s.mem (COO.height m)) :
    OutputsSlice t.mem 0 (graphEnc.encode ⟨n,m,H⟩) := by
  obtain ⟨triples,num⟩ := MatrixAlgorithms.split (l := COO.triplesEnc.encode G.coords.triples)
    (r := [Sum.inl (β := ℝ) n]) stored
  rw [zero_add,COO.triples_length,outputsSlice_cons] at num
  change OutputsSlice t.mem 0 (H.cells ++ [Sum.inl (β := ℝ) n])
  apply joinSlices
  · rw [Workspace.pattern_fields] at triples
    obtain ⟨pref,_⟩ := splitCells triples
    rw [Graph.cells,Workspace.pattern_fields]
    apply joinSlices
    · have same : Workspace.pattern H.coords = Workspace.pattern G.coords := by
        simp only [Workspace.pattern,Graph.coords,src,dst]
      rw [same]
      apply Record.keepSlice pref
      intro j _ hi
      rw [Workspace.pattern_length,zero_add] at hi
      exact before j hi
    rw [Workspace.pattern_length,zero_add]
    intro j hj
    rw [Workspace.fields,List.length_ofFn] at hj
    simpa [Workspace.fields,Graph.coords] using weights ⟨j,hj⟩
  rw [Graph.cells,COO.triples_length,zero_add,outputsSlice_cons]
  exact ⟨last.trans num.1,by simp [OutputsSlice]⟩

end GraphAlgorithms.Edges
