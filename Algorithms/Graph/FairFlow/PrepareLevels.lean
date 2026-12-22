import Algorithms.Graph.FairFlow.Header
import Algorithms.Graph.FairFlow.RestoredProgram
import Algorithms.Graph.FairFlow.StreamLevels

/-! Refine the raw labels next to the terminals and put the owner table
directly on page one. Pair keys use the future report area as scratch. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.LevelOrder
open MatrixAlgorithms MatrixAlgorithms.Workspace RAMLib RAMLib.Algebraic RAMLib.Registers
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Balance
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
    {G : Network V E} {N T L M w : ℕ} {u v : V} {δ c : ℝ} {ps : List (V → V)}

def args : List (Reg × Slot) := [(0,32),(1,33),(2,34),(14,63),(15,slot 1)]

def prepare : Workspace.Program := .seq (invokeWith args (stream 66)) install

def fee (n m : ℕ) := args.length+time n m+8

def tableBase (G : Network V E) (N : ℕ) :=
  Expanded.offset (stride N) (Fintype.card ↥(live G.cap))

def data (G : Network V E) (N : ℕ) (u v : V) (ps : List (V → V)) : ℕ → Cells
  | 0 => keys (terminals u v) ++ streamInput (tableBase G N) id ps
  | 2 => G.solverGraph.indexed.cells
  | _ => []

def hierarchy (ps : List (V → V)) := concreteLevels (Fintype.equivFin V) id ps

omit [DecidableEq V] in
theorem hierarchy_length (ps : List (V → V)) : (hierarchy ps).length = ps.length+1 :=
  (concreteLevels_same _ id ps).length_eq.symm.trans (levels_length id ps)

theorem prepares
    (dim : G.solverGraph.Dimensions (tests (hierarchy ps)) N)
    (size : (ownerCells _ u (layers (hierarchy ps))).length < stride N)
    (room : tableBase G N+Fintype.card V*Fintype.card V < 2^w) :
    Prepares G (tests (hierarchy ps)) (layers (hierarchy ps)) N w T L M u v δ c
      prepare (fee (Fintype.card V) ps.length) (data G N u v ps) := by
  intro s ready regs stored extra
  let a := stride N
  let p := base a 1
  let k := tableBase G N
  let xs := streamInput k id ps
  let ys := queryCells (layers (hierarchy ps))
  have count := dim.rows
  rw [Fintype.card_prod,Fintype.card_fin,hierarchy_length] at count
  have vert := dim.vertices
  have pos := dim.pos
  have len : (keys (terminals u v)).length = 2 := List.length_ofFn
  have small : (keys (terminals u v) ++ xs).length < a := by
    rw [List.length_append,len,stream_length]
    unfold a stride; omega
  have bound : ys.length < a := by
    rw [owner_length] at size
    rw [show ys = queryCells _ from rfl,query_length]
    exact size
  have dest : (ps.length+2)*(Fintype.card V+1) < a := by
    rw [owner_length,Fintype.card_fin,hierarchy_length] at size
    exact size
  have left := of_pages (s := s) (i := 0) stored (by decide) small
  have graph := of_pages (s := s) (i := 2) stored (by decide) (graphFits dim)
  have src : OutputsSlice s.mem 64 (keys (terminals u v) ++ xs) := by
    have h := left.data
    rw [show base (stride N) 0 = 64 by simp [base]] at h
    exact h
  obtain ⟨idx,rows⟩ := splitCells src
  rw [len] at rows
  have addr : p = 64+a := by simp [p,base]
  have top : k = 64+32*a+3+Fintype.card ↥(live G.cap) := rfl
  have gap : p+(ps.length+2)*(Fintype.card V+1) ≤ k := by omega
  have raw : 66+xs.length ≤ p := by rw [List.length_append,len] at small; omega
  have nreg : get s 34 = .inl (Fintype.card V) := by rw [regs]; rfl
  have val : get s 63 = .inl ((ps.length+1)*Fintype.card V+1) := by
    rw [regs]
    change Sum.inl (Fintype.card (Option (Fin (hierarchy ps).length × V))) = _
    rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,hierarchy_length]
  obtain ⟨d,run,bank,out,fr⟩ := invokeWith_spec (r := 24)
    (P := fun e => OutputsSlice e.mem p ys ∧
      ∀ j < k, j < 68 ∨ p+(ps.length+2)*(Fintype.card V+1) ≤ j → e.mem j = s.mem j)
    (args := args) (body := stream 66) (cost := time (Fintype.card V) ps.length)
    ready.valid (by simp [args]) (by
      intro z mem setup
      change args.map (fun r => z.regs r.1) = args.map (fun r => get s r.2) at setup
      simp only [args,List.map_cons,List.map_nil,List.cons.injEq,ready.one,ready.zero,ready.ptr,
        nreg,val] at setup
      obtain ⟨zero,one,num,high,dst,_⟩ := setup
      obtain ⟨t,go,labels,keep⟩ := stream_spec (s := z) (q := 66) id ps ⟨one,num⟩ zero dst high
        (by rw [mem]; exact rows) raw gap room
      exact ⟨t,go,labels,fun j lt sep => (keep j lt sep).trans (congrFun mem j)⟩)
  change get d = get s at bank
  change ∀ j < k, _ → d.mem j = s.mem j at fr
  have ends : Packed a d 0 (keys (terminals u v)) :=
    by
      refine ⟨by unfold a stride; omega,?_⟩
      rw [show base a 0 = 64 by simp [base]]
      apply Record.keepSlice idx
      intro j _ hi
      rw [len] at hi
      exact fr j (by omega) (.inl (by omega))
  have edges : Packed a d 2 G.solverGraph.indexed.cells := by
    have fits := graphFits dim
    change G.solverGraph.indexed.cells.length < a at fits
    refine ⟨fits,Record.keepSlice graph.data ?_⟩
    intro j lo hi
    change 64+2*a ≤ j at lo
    change j < 64+2*a+G.solverGraph.indexed.cells.length at hi
    exact fr j (by omega) (.inr (by omega))
  have tail := Record.keepSlice (other := d.mem) extra (by
    intro j lo hi
    rw [Expanded.params,List.length_cons,List.length_cons,index_length] at hi
    change 64+32*a ≤ j at lo
    change j < 64+32*a+_ at hi
    exact fr j (by omega) (.inr (by omega)))
  obtain ⟨t,write,resident,frame⟩ := install_spec (o := layers (hierarchy ps))
    (ready.keep bank) ends ⟨bound,out⟩ edges
  exact ⟨t,run.seq write,frame.regs.trans bank,resident,
    Record.keepSlice tail fun j le _ => (frame.before le_rfl).high j le⟩

theorem data_valid (dim : G.solverGraph.Dimensions (tests (hierarchy ps)) N)
    (size : (ownerCells _ u (layers (hierarchy ps))).length < stride N)
    (room : tableBase G N+Fintype.card V*Fintype.card V < 2^w) (v : V) (i : ℕ) :
    Record.Valid w (data G N u v ps i) := by
  have base : 64+32*stride N < 2^w := by
    unfold tableBase Expanded.offset Expanded.start at room
    omega
  have bound := dim.vertices
  rw [owner_length,Fintype.card_fin,hierarchy_length] at size
  have le : ps.length+1+1 ≤ (ps.length+1+1)*(Fintype.card V+1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have fit : Fintype.card V < 2^w := by unfold stride at base; omega
  unfold data
  split
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact keys_valid _ fit x h
    simp only [streamInput,List.mem_cons,List.mem_flatMap,Refinement.row,List.mem_ofFn] at h
    rcases h with rfl|rfl|⟨P,_,j,rfl⟩
    · exact decide_eq_true (by omega : ps.length < 2^w)
    · exact decide_eq_true (by omega : tableBase G N < 2^w)
    exact decide_eq_true ((labels (Fintype.equivFin V) P j).isLt.trans fit)
  · exact solverData_valid dim base (queryOwners (layers (hierarchy ps))) u v 2
  simp [Record.Valid]

set_option maxRecDepth 8192 in
theorem program_size : (withPreparation prepare).size < 2^14 := by decide +kernel

/-- The dimensions and tuning parameters suffice for all header cells.
Only the raw input page depends on partition labels. -/
def rowInput (G : Network V E) (ps : List (V → V)) (N T L M : ℕ)
    (u v : V) (δ c : ℝ) :=
  let n := Fintype.card V
  let m := Fintype.card ↥(live G.cap)
  let r := (ps.length+1)*n
  encode (stride N) 32 (solverHeader n m r (ps.length+1) r N T L M δ c)
    (data G N u v ps) ++ Expanded.params G.liveIndex G.unitCap

theorem rowInput_eq (G : Network V E) (ps : List (V → V)) (N T L M : ℕ)
    (u v : V) (δ c : ℝ) :
    rowInput G ps N T L M u v δ c =
      restoredInputFrom (data G N u v ps) G (tests (hierarchy ps)) (layers (hierarchy ps))
        N T L M u δ c := by
  have num : testEntries (tests (hierarchy ps)) = (ps.length+1)*Fintype.card V := by
    rw [tests,testEntries]
    refine (Equiv.sum_comp (decode V (hierarchy ps).length)
      (fun i => (testsAt (hierarchy ps) i).card)).trans ?_
    rw [← testEntries,testsAt_entries,hierarchy_length]
  rw [restoredInputFrom,layout_header,num,Fintype.card_prod,Fintype.card_fin,hierarchy_length]
  rfl

def RunFromRows (G : Network V E) (ps : List (V → V)) (N B w T L M : ℕ)
    (u v : V) (δ c : ℝ) :=
  RestoredRunOn prepare (fee (Fintype.card V) ps.length) (rowInput G ps N T L M u v δ c)
    G (tests (hierarchy ps)) N B w T L M u v δ c

theorem run_from_rows {B : ℕ} (dim : G.solverGraph.Dimensions (tests (hierarchy ps)) N)
    (wide : Cslib.WordRAM.logWidth 8 (Fintype.card E) ≤ w) (fit : 16*N < 2^w)
    (square : Fintype.card V*Fintype.card V < 2^w)
    (size : (ownerCells _ u (layers (hierarchy ps))).length < stride N)
    (depth : ps.length ≤ B+1) (ne : u ≠ v) (hd : 0 < δ) (T L M : ℕ) (c : ℝ) :
    RunFromRows G ps N B w T L M u v δ c := by
  have room : tableBase G N+Fintype.card V*Fintype.card V < 2^(w+6) := by
    have pos := dim.pos
    have edges := dim.edges
    unfold tableBase Expanded.offset Expanded.start stride
    rw [pow_add]
    omega
  rw [RunFromRows,rowInput_eq]
  exact restored_from dim wide fit size (by rw [Fintype.card_fin,hierarchy_length]; omega)
    ne hd T L M c program_size (fun _ => data_valid dim size room v) (prepares dim size room)

end GraphAlgorithms.Congestion.Network.LevelOrder
