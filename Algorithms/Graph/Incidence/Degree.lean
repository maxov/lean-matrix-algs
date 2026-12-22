import Algorithms.Graph.Incidence.Transpose
import Algorithms.Matrix.Sparse.Layout

/-! Degree assembly uses the original weight array for both scatters.
The vertex count at the end of the input also serves as the length
word of the output. No vertex vector is supplied. -/
namespace GraphAlgorithms.Edges
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w r c v p : ℕ} {G : Graph n m} {s : D}

def degreeBody := both (endpoint 7 12) (endpoint 5 12)

theorem degree_spec (tab : Table G G.weight w r c v v p s) (cursor : s.regs 13 = .inl p)
    (rows : s.regs 14 = .inl n) (room : p+n < 2^w) :
    ∃ t, ExecWithin w degreeBody s t (4*n+22*m+10) ∧ Writes w degreeBody s p n ∧
      Holds t p G.degree ∧ Outside s t p n := by
  rw [show 22*m = m*(4+4+14) by omega]
  exact both_spec (source_values G G.weight) (target_values G G.weight) tab cursor rows room

structure Input where
  n : ℕ
  m : ℕ
  G : Graph n m

def graphEnc : ValueEncoding real Input :=
  (encProd COO.triplesEnc encWord).comap (fun z => (z.G.coords.triples,z.n)) (by
    rintro ⟨n,m,G⟩ ⟨r,k,H⟩ h
    obtain ⟨h,rfl⟩ := Prod.mk.inj h
    have same : m = k := by simpa [COO.triples] using congrArg (fun t => t.2.2.length) h
    subst k
    have e : G = H := Graph.cells_inj (congrArg COO.triplesEnc.encode h)
    rw [e])

instance : RealEncodable Input := ⟨graphEnc⟩

def degreeSetup : Block := .seq COO.locate <| .seq (.op (.copy 16 14)) <|
  .seq (.op (.load 14 14)) <| .seq (.op (.copy 4 12)) <| .seq (.op (.copy 13 12))
    (.op (.copy 12 6))

def degrees : Block := degreeSetup.seq degreeBody

theorem degree_run (a : Input) (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 (graphEnc.encode a)) (room : COO.width a.m+a.n < 2^w) :
    ∃ t, ExecWithin w degrees s t (4*a.n+22*a.m+25) ∧
      slice 16 vectorEnc w (List.ofFn a.G.degree) t ∧ Outside s t (COO.width a.m) a.n := by
  obtain ⟨triples,num⟩ := MatrixAlgorithms.split (l := COO.triplesEnc.encode a.G.coords.triples)
    (r := [.inl a.n]) stored
  obtain ⟨len,mat⟩ := COO.unpack_arrays (A := a.G.coords) triples
  simp only [zero_add] at mat
  rw [zero_add,COO.triples_length,outputsSlice_cons] at num
  have wf : COO.width a.m < 2^w := by omega
  have eq : COO.width a.m = COO.height a.m+1 := rfl
  have hr : 1+a.m ≤ COO.width a.m := by unfold COO.width COO.height COO.weights COO.columns; omega
  have hc : COO.columns a.m+a.m ≤ COO.width a.m := by unfold COO.width COO.height COO.weights; omega
  have hv : COO.weights a.m+a.m ≤ COO.width a.m := by unfold COO.width COO.height; omega
  obtain ⟨d,loc,h,mem⟩ := COO.locate_spec zero len wf
  have start : ∃ e, Exec w degreeSetup s e 15 ∧
      COO.Pointers e a.m 1 (COO.columns a.m) (COO.weights a.m) (COO.weights a.m) (COO.width a.m) ∧
      e.regs 13 = .inl (COO.width a.m) ∧ e.regs 14 = .inl a.n ∧
      e.regs 16 = .inl (COO.height a.m) ∧ e.mem = s.mem := by
    unfold degreeSetup
    refine ⟨_,thenDo 5 loc <| thenDo 4 (exec_copy h.h (by omega)) <|
      thenDo 3 (exec_read (a := COO.height a.m) (v := .inl a.n) (by exact h.h)
        ((congrFun mem _).trans num.1) (by omega) (decide_eq_true (show a.n < 2^w by omega))) <|
      thenDo 2 (exec_copy (n := COO.width a.m) (by exact h.w) wf) <|
      thenDo 1 (exec_copy (n := COO.width a.m) (by exact h.w) wf)
        (exec_copy (n := COO.weights a.m) (by exact h.val) (by omega)),
      ⟨⟨h.one,h.len⟩,h.row,h.col,h.val,rfl,rfl⟩,rfl,rfl,rfl,mem⟩
  obtain ⟨e,setup,ptr,cur,rows,ret,same⟩ := start
  have edges := mat.keep (d := e) (len := a.n) (fun i _ => congrFun same i) hr hc hv
  obtain ⟨t,run,_,out,rest⟩ := degree_spec (G := a.G)
    ⟨ptr,edges,edges.weight,hr,hc,hv,hv,wf⟩ cur rows room
  have result := (preserves run (show saves degreeBody from by decide) 16 (by decide)).trans ret
  exact ⟨_,(setup.within.seq run).mono (by omega),vector_result result (by omega)
    ((rest _ (by omega)).trans ((congrFun same _).trans num.1)) out,
    fun i hi => (rest i hi).trans (congrFun same i)⟩

def ready : Rep real 24 Input :=
  fun w a s => entry graphEnc w a s ∧ COO.width a.m+a.n < 2^w

theorem degree_time : Realizes degrees ready (slice 16 vectorEnc)
    (fun a => List.ofFn a.G.degree) (fun a => 4*a.n+22*a.m+25)
    (fun s t => ∃ a, OutputsSlice s.mem 0 (graphEnc.encode a) ∧ Outside s t (COO.width a.m) a.n) := by
  rintro w a _ ⟨⟨_,_,rfl⟩,room⟩
  obtain ⟨t,run,out,rest⟩ := degree_run a rfl (initial_slice _) room
  exact ⟨_,run,out,a,initial_slice _,rest⟩

theorem degree_work : RealComputableInO (fun a : Input => List.ofFn a.G.degree)
    (· + 1) (fun a => a.n+a.m) := by
  apply degree_time.work (k := 8) (c := 26) (by decide) (by decide) (by decide) _ (fun _ => by omega)
  intro a w hw fit
  obtain ⟨wide,room⟩ := space_of_width hw
  exact ⟨⟨wide,fit,rfl⟩,by unfold COO.width COO.height COO.weights COO.columns; omega⟩

end
end GraphAlgorithms.Edges
