import Algorithms.Graph.Connectivity.Scan
import Algorithms.Matrix.Order.TournamentSort

/-! Sort the edge indices once, scan for the last successful union,
then rebuild the strict components. The graph itself is read-only. -/
noncomputable section
namespace GraphAlgorithms.Kruskal
open MatrixAlgorithms MatrixAlgorithms.Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m w : ℕ} {G : Graph n m} {s : D}

def sortEdges : Block :=
  .seq Edges.locateGraph <| .seq (.op (.copy 4 12)) <| .seq (.op (.copy 7 6)) Tournament.sort

def space (n m : ℕ) := 4*m+1+n

theorem sortEdges_spec (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 (Edges.graphEnc.encode ⟨n,m,G⟩))
    (wide : 2*n < 2^w) (room : COO.width m + space n m < 2^w) :
    ∃ d xs, ExecWithin w sortEdges s d (13+Tournament.sortTime m) ∧
      d.regs 0 = .inl 0 ∧ d.regs 4 = .inl (COO.width m) ∧
      Items xs d ∧ xs.length = m ∧ Descending G xs ∧ (∀ e, e ∈ xs) ∧
      Outside s d (COO.width m) (space n m) := by
  have fit := room
  unfold space COO.width COO.height COO.weights COO.columns at fit
  have ok : COO.width m < 2^w := by unfold space at room; omega
  obtain ⟨a,loc,h,_,data,mem⟩ := Edges.locateGraph_spec zero stored (by omega) ok
  have ptr := exec_copy (dst := 4) h.w ok
  have addr := exec_copy (s := a.set 4 (.inl (COO.width m))) (a := 6) (dst := 7)
    h.val (by unfold COO.weights COO.columns; omega : COO.weights m < 2^w)
  let b := (a.set 4 (.inl (COO.width m))).set 7 (.inl (COO.weights m))
  have input : Tournament.Input w m (COO.weights m) (COO.width m) b :=
    ⟨⟨h.one,h.len⟩,h.zero,rfl,rfl,by unfold COO.width COO.height; omega,
      by unfold space at room; omega,by omega⟩
  obtain ⟨d,run,env,π,mono,rank⟩ := Tournament.sort_spec (v := G.weight) input data
  let xs := (List.ofFn π).reverse
  refine ⟨d,xs,(loc.within.seq (ptr.within.seq (addr.within.seq run))).mono (by omega),
    env.zero,env.order,?_,by simp [xs],?_,?_,?_⟩
  · unfold Items xs
    rw [List.reverse_reverse,List.map_ofFn]
    intro j hj
    simpa using rank.vertex ⟨j,by simpa using hj⟩
  · exact List.pairwise_reverse.mpr (List.pairwise_ofFn.mpr fun _ _ lt => mono lt.le)
  · intro e
    exact List.mem_reverse.mpr (List.mem_ofFn.mpr (π.surjective e))
  intro i hi
  exact (env.frame i (by unfold space at hi; omega)).trans (congrFun mem i)

def setup : Block :=
  .seq Edges.locateGraph <| .seq (.op (.copy 4 12)) <|
    .seq (.op (.alu .wordAdd 18 ![4,2])) (.op (.const 19 (.rational 0)))

theorem setup_spec (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 (Edges.graphEnc.encode ⟨n,m,G⟩))
    (wide : 2*n < 2^w) (room : forest m+n < 2^w) :
    ∃ d, Exec w setup s d 14 ∧ Header m 0 d ∧ Arrays G d ∧
      d.regs 17 = .inl n ∧ d.regs 18 = .inl (forest m) ∧ d.mem = s.mem := by
  unfold forest at room
  obtain ⟨a,loc,h,num,_,mem⟩ := Edges.locateGraph_spec zero stored (by omega)
    (by omega : COO.width m < 2^w)
  have set := exec_copy (dst := 4) h.w (by omega : COO.width m < 2^w)
  let b := a.set 4 (.inl (COO.width m))
  have add := exec_wordAdd (x := b) (a := 4) (b := 2) (dst := 18) rfl h.len (by omega : COO.width m+m < 2^w)
  obtain ⟨triples,_⟩ := MatrixAlgorithms.split (l := COO.triplesEnc.encode G.coords.triples)
    (r := [Sum.inl (β := ℝ) n]) stored
  have mat := (COO.unpack_arrays (A := G.coords) triples).2
  simp only [zero_add] at mat
  refine ⟨_,loc.seq (set.seq (add.seq exec_zero)),⟨h.zero,h.one,h.len,rfl,h.col,h.val,h.row,rfl⟩,
    ?_,num,rfl,mem⟩
  exact ⟨fun i => (congrFun mem _).trans (mat.row i),fun i => (congrFun mem _).trans (mat.col i),
    fun i => (congrFun mem _).trans (mat.weight i)⟩

def search : Block :=
  .seq sortEdges <| .seq setup <| .seq scanEdges <| .seq (.op (.copy 19 20))
    (.seq scanEdges (.op (.copy 20 19)))

def time (n m : ℕ) := 29+Tournament.sortTime m+2*scanTime n m

theorem search_spec (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 (Edges.graphEnc.encode ⟨n,m,G⟩))
    (wide : 2*n < 2^w) (room : COO.width m + space n m < 2^w) :
    ∃ d xs, ExecWithin w search s d (time n m) ∧ Descending G xs ∧ (∀ e, e ∈ xs) ∧
      let t := (sweep G 0 xs).level
      UnionFind.Table (sweep G t xs).sets (forest m) w d ∧
      d.regs 0 = .inl 0 ∧ d.regs 1 = .inl 1 ∧ d.regs 20 = .inr t ∧
      Outside s d (COO.width m) (space n m) := by
  obtain ⟨a,xs,sort,z,_,items,size,desc,all,fr⟩ := sortEdges_spec zero stored wide room
  have old : OutputsSlice a.mem 0 (Edges.graphEnc.encode ⟨n,m,G⟩) := by
    apply Record.keepSlice stored
    intro i _ hi
    change i < 0+(G.cells ++ [Sum.inl (β := ℝ) n]).length at hi
    rw [zero_add,List.length_append,Graph.cells,COO.triples_length] at hi
    exact fr _ (.inl hi)
  have fit : forest m+n < 2^w := by unfold forest; unfold space at room; omega
  obtain ⟨b,init,h,mat,len,base,mem⟩ := setup_spec z old wide fit
  have sorted : Items xs b := by unfold Items; rw [mem]; exact items
  obtain ⟨c,first,tab,level,hdr,keep⟩ := scan_spec h mat sorted size len base wide fit
  let t := (sweep G 0 xs).level
  have copy := exec_realCopy (w := w) (b := 19) level
  let u := c.set 19 (.inr t)
  have h₁ : Header m t u :=
    ⟨hdr.zero,hdr.one,hdr.len,hdr.order,hdr.dst,hdr.weight,hdr.src,rfl⟩
  have same : Outside b u (forest m) n := keep
  have arr := mat.keep same (by unfold forest COO.width COO.height COO.weights COO.columns; omega)
    (by unfold forest COO.width COO.height COO.weights; omega)
    (by unfold forest COO.width COO.height; omega)
  obtain ⟨v,second,out,_,last,rest⟩ := scan_spec h₁ arr (sorted.keep size.le same)
    size tab.len tab.base wide fit
  have back := exec_realCopy (w := w) (b := 20) last.lo
  refine ⟨_,xs,(sort.seq (init.within.seq (first.seq (copy.within.seq (second.seq back.within))))).mono
    (by unfold time; omega),desc,all,out.keep rfl rfl rfl,last.zero,last.one,rfl,?_⟩
  intro i hi
  have away : i < forest m ∨ forest m+n ≤ i := by unfold forest; unfold space at hi; omega
  exact (rest i away).trans ((keep i away).trans ((congrFun mem _).trans (fr i hi)))

end GraphAlgorithms.Kruskal
