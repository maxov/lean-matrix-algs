import Algorithms.Graph.Incidence.Unit
import Algorithms.Matrix.Sparse.Compress

/-! Normalize the weights, discard zero slots and retain a map back to
the original edge numbers. The result starts at the vertex count. -/
noncomputable section
namespace GraphAlgorithms.Edges
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Indexed.Select
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {n m k w : ℕ} {s : D} {G : Graph n m} {j : Fin k → Fin m}

def reduceGraph : Block :=
  .seq normalizeWeights <| .seq COO.locate <| .seq (.op (.alu .wordAdd 4 ![12,1])) COO.compress

def reducedEnc := encProd encWord (encProd encReal (encProd indexEnc COO.triplesEnc))

def reduced (G : Graph n m) (j : Fin k → Fin m) :=
  (n,G.unitWeight,indices j,(G.inUnits.coords.retain j).triples)

theorem reduced_cells (G : Graph n m) (j : Fin k → Fin m) :
    reducedEnc.encode (reduced G j) =
      .inl n :: .inr G.unitWeight :: G.inUnits.coords.compressed j := rfl

theorem reduced_valid (G : Graph n m) (j : Fin k → Fin m) (hn : n < 2^w)
    (hm : m < 2^w) (hk : k < 2^w) : Record.Valid w (reducedEnc.encode (reduced G j)) := by
  intro a ha
  rw [reduced_cells,COO.compressed,index_cells] at ha
  simp only [List.mem_cons,List.mem_append,List.mem_ofFn] at ha
  rcases ha with rfl|rfl|(rfl|⟨i,rfl⟩)|h
  · exact decide_eq_true hn
  · rfl
  · exact decide_eq_true hk
  · exact decide_eq_true ((j i).isLt.trans hm)
  exact Workspace.triples_valid _ hn hn hk a h

theorem reduceGraph_state (h : Selection G.inUnits.weight j)
    (zero : s.regs 0 = .inl 0) (stored : OutputsSlice s.mem 0 (graphEnc.encode ⟨n,m,G⟩))
    (hn : n < 2^w) (room : COO.width m+1+4*(k+1) < 2^w) :
    ∃ t, ExecWithin w reduceGraph s t (65*m+74) ∧ slice 14 reducedEnc w (reduced G j) t ∧
      Outside s t (COO.weights m) (m+2+4*(k+1)) ∧
      Bounds t m ∧ t.regs 6 = .inl (COO.weights m) ∧ t.regs 14 = .inl (COO.height m) ∧
      Holds t (COO.weights m) G.inUnits.weight := by
  have bound := room
  unfold COO.width COO.height COO.weights COO.columns at bound
  obtain ⟨u,scale,⟨p,addr,_,_,arr,_⟩,fr⟩ := normalizeWeights_spec G zero stored hn (by omega)
  have z := (Frame.saved scale 0 (by decide)).trans zero
  rw [z,Sum.inl.injEq] at addr
  subst p
  change OutputsSlice u.mem 0 ((G.inUnits.cells ++ [Sum.inl (β := ℝ) n]) ++
    [Sum.inr (α := ℕ) G.unitWeight]) at arr
  rw [List.append_assoc] at arr
  obtain ⟨triples,last⟩ := MatrixAlgorithms.split (l := G.inUnits.cells)
    (r := [.inl n,.inr G.unitWeight]) arr
  obtain ⟨len,mat⟩ := COO.unpack_arrays (s := u) (A := G.inUnits.coords) triples
  simp only [zero_add] at mat
  rw [Graph.cells,COO.triples_length,zero_add,outputsSlice_cons,outputsSlice_cons] at last
  obtain ⟨d,loc,pointers,mem⟩ := COO.locate_spec z len (by omega : COO.width m < 2^w)
  have advance := exec_wordAdd (dst := 4) pointers.w pointers.one (by omega : COO.width m+1 < 2^w)
  let e := d.set 4 (.inl (COO.width m+1))
  have input : COO.Arrays e 1 (COO.columns m) (COO.weights m) G.inUnits.coords := by
    exact ⟨fun i => (congrFun mem _).trans (mat.row i),
      fun i => (congrFun mem _).trans (mat.col i),fun i => (congrFun mem _).trans (mat.weight i)⟩
  obtain ⟨t,run,_,out,regs,rest⟩ := COO.compress_spec (s := e) (A := G.inUnits.coords)
    (p := COO.width m+1) h ⟨pointers.one,pointers.len⟩ pointers.row pointers.col pointers.val
    rfl input (by unfold COO.width COO.height COO.weights COO.columns; omega)
    (by unfold COO.width COO.height COO.weights; omega) (by unfold COO.width COO.height; omega)
    hn hn room
  have keep (i) (hi : i < COO.width m+1 ∨ COO.width m+1+4*(k+1) ≤ i) :
      t.mem i = u.mem i := (rest i hi).trans (congrFun mem _)
  refine ⟨t,(scale.seq (loc.within.seq (advance.within.seq run))).mono (by omega),
    ⟨COO.height m,(regs 14 (by decide)).trans pointers.h,by unfold COO.width at room; omega,
      ?_,?_,reduced_valid G j hn (by omega) (by omega)⟩,?_,
    ⟨(regs 1 (by decide)).trans pointers.one,(regs 2 (by decide)).trans pointers.len⟩,
    (regs 6 (by decide)).trans pointers.val,(regs 14 (by decide)).trans pointers.h,
    fun i => (keep _ (.inl (by unfold COO.width COO.height; omega))).trans (mat.weight i)⟩
  · rw [reduced_cells,List.length_cons,List.length_cons,COO.compressed_length]
    unfold COO.width at room; omega
  · rw [reduced_cells,outputsSlice_cons,outputsSlice_cons]
    exact ⟨(keep _ (.inl (by unfold COO.width; omega))).trans last.1,
      (keep _ (.inl (by unfold COO.width; omega))).trans last.2.1,out⟩
  intro i hi
  exact (keep i (by unfold COO.width COO.height; omega)).trans (fr i (by omega))

theorem reduceGraph_spec (h : Selection G.inUnits.weight j)
    (zero : s.regs 0 = .inl 0) (stored : OutputsSlice s.mem 0 (graphEnc.encode ⟨n,m,G⟩))
    (hn : n < 2^w) (room : COO.width m+1+4*(k+1) < 2^w) :
    ∃ t, ExecWithin w reduceGraph s t (65*m+74) ∧ slice 14 reducedEnc w (reduced G j) t ∧
      Outside s t (COO.weights m) (m+2+4*(k+1)) := by
  obtain ⟨t,run,out,rest,_⟩ := reduceGraph_state h zero stored hn room
  exact ⟨t,run,out,rest⟩

def reduceInput (a : Input) :=
  reduced a.G (selected a.G.inUnits.weight).get

theorem reduceInput_eq (h : Selection G.inUnits.weight j) :
    reduceInput ⟨_,_,G⟩ = reduced G j := by
  obtain rfl := h.length
  have same : j = (selected G.inUnits.weight).get :=
    List.ofFn_injective (h.trans (List.ofFn_get _).symm)
  rw [same]
  rfl

def reduceReady : Rep real 24 Input :=
  fun w a s => entry graphEnc w a s ∧ COO.width a.m+1+4*(a.m+1)+a.n < 2^w

theorem reduceGraph_time : Realizes reduceGraph reduceReady (slice 14 reducedEnc)
    reduceInput (fun a => 65*a.m+74)
    (fun s t => ∃ a, OutputsSlice s.mem 0 (graphEnc.encode a) ∧
      Outside s t (COO.weights a.m) (a.m+2+4*((selected a.G.inUnits.weight).length+1))) := by
  rintro w a _ ⟨⟨_,_,rfl⟩,room⟩
  have := length_le a.G.inUnits.weight
  obtain ⟨t,run,out,rest⟩ := reduceGraph_spec (G := a.G) (selection _)
    rfl (initial_slice _) (by omega : a.n < 2^w) (by omega)
  exact ⟨t,run,out,a,initial_slice _,rest⟩

theorem reduceGraph_work : UniformComputableInOLogWord graphEnc reducedEnc reduceInput
    (fun a => a.n+a.m) (· + 1) := by
  apply reduceGraph_time.work (k := 8) (c := 75) (by decide) (by decide) (by decide) _
    (fun _ => by omega)
  intro a w hw fit
  obtain ⟨wide,room⟩ := space_of_width hw
  exact ⟨⟨wide,fit,rfl⟩,by unfold COO.width COO.height COO.weights COO.columns; omega⟩

end GraphAlgorithms.Edges
