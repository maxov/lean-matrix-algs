import Algorithms.Graph.FairFlow.FlowColumns

/-! Scan the ordinary arcs in solver order. Zero flow after applying
the cut is discarded. A negative flow retains its sign. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] {A W L C : Finset V}
    {w p q z r lo hi : ℕ} {s : D} {d : V → ℝ}
local notation "N" => Fintype.card V
local notation "base" => leafBase N (pathWidth V)
variable [Fintype E] {G : Network V E} {y : E → ℝ} {u : ℝ}
local notation "nodes" => nodeBase N (pathWidth V)
local notation "keys" => ordinaryKeys G A
local notation "count" => List.length (ordinaryKeys G A)

def flowRows : Block :=
  Algebraic.Record.gather 3 2 4 1 [19,13,14,12] flowStep (.test .eq ![12,11])

theorem flowRows_spec [DecidableEq E]
    (sub : live (scaledFlow G A C y u) ⊆ live (G.induced A).cap)
    (md : p+count ≤ lo) (mx : q+A.card ≤ lo) (my : r+3*count ≤ lo)
    (wide : hi < 2^w) (ord : lo ≤ hi) (three : 3 < 2^w)
    (fit : base+2*A.card < 2^w) (slots : nodes+3*count < 2^w) :
    Algebraic.Record.Writer w 4 lo hi (FlowColumns G A C y u p q r) flowRows
      (Extractor.edgeData (G.induced A) (forestLayout G A) (scaledFlow G A C y u))
      (1+(count*35+2)) := by
  let f := scaledFlow G A C y u
  have inside (i : Fin count) : G.src ((keys).get i) ∈ A ∧ G.dst ((keys).get i) ∈ A := by
    have he : (keys).get i ∈ keys := List.get_mem ..
    obtain ⟨x,y⟩ := List.mem_filter.mp he
    exact ⟨(mem_outgoing ..).mp x,(of_decide_eq_true y).1⟩
  have addr {v : V} (hv : v ∈ A) : base+2*localIndex A v < 2^w := by
    have := localIndex_lt hv
    omega
  have node (i : Fin count) : nodes+3*i.val < 2^w := by omega
  rw [edge_records _ _ _ sub]
  let isLive := fun e => decide (f e ≠ 0)
  let entry := fun i : Fin count => let e := (keys).get i
                                    edgeRecordAt base nodes i.val
                                      (localIndex A (G.src e)) (localIndex A (G.dst e)) (f e)
  refine Algebraic.Record.gather_spec (lo := lo) (idx := 3) (len := 2) (ptr := 4) (one := 1)
    (is := [19,13,14,12]) (body := flowStep) (drop := .test .eq ![12,11]) (b := 23)
    (isLive ∘ (keys).get) entry (fun _ => rfl) ?_
    (by decide) (by decide) (by decide) (by omega) wide
    (FlowColumns G A C y u p q r) [1,2,5,6,7,8,9,10,11,17,18,20]
    (fun _ h => ⟨h.len,h.one⟩) (by decide) (by decide) (by rfl) ?_ ?_
  · intro i _
    simp [entry,edgeRecordAt,Algebraic.Record.Valid,admissible,node]
    exact ⟨addr (inside i).1,addr (inside i).2⟩
  · intro s t h reg mem
    refine ⟨(reg _ (by decide)).trans h.one,(reg _ (by decide)).trans h.len,
      (reg _ (by decide)).trans h.arcs,(reg _ (by decide)).trans h.cut,
      (reg _ (by decide)).trans h.flow,(reg _ (by decide)).trans h.unit,
      (reg _ (by decide)).trans h.start,(reg _ (by decide)).trans h.stride,
      (reg _ (by decide)).trans h.zero,(reg _ (by decide)).trans h.node,
      (reg _ (by decide)).trans h.three,(reg _ (by decide)).trans h.scale,
      Algebraic.Record.keepSlice h.signed ?_,Algebraic.Record.keepSlice h.removed ?_,
      Algebraic.Record.keepSlice h.data ?_⟩
    all_goals intro i _ g; simp only [flags,Traversal.column_length,ordinary_length,List.length_map] at g
    all_goals exact mem i (by omega)
  intro i s h cur
  obtain ⟨l,r⟩ := inside i
  obtain ⟨x,y⟩ := ordinary_fields h.data i
  have := localIndex_lt l
  have := localIndex_lt r
  obtain ⟨t,go,next,mem,slot,left,right,val⟩ := flowStep_spec cur h.one h.unit h.start h.stride
    h.flow h.cut h.arcs h.node h.three h.scale x y (Algebraic.Record.mapAt h.signed i)
    (flag_cell h.removed l) (flag_cell h.removed r) (by omega) (by omega) (by omega)
    (by omega) three (addr l) (addr r) (node i)
  rw [scaledFlow_eq l r] at val
  refine ⟨t,go,next,mem,?_,fun _ => by simp [entry,f,edgeRecordAt,slot,left,right,val]⟩
  have eq := eq_eval w val ((Frame.saved go 11 rfl).trans h.zero)
  simpa [isLive,f] using eq

end GraphAlgorithms.Congestion.Network.Regional
