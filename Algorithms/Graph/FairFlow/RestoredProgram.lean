import Algorithms.Matrix.Workspace.BlockInput
import Algorithms.Graph.FairFlow.Query
import Algorithms.Graph.FairFlow.Pages
import Algorithms.Matrix.Workspace.Expanded

/-! Solve, validate and return the flow in the original units and edge order
in one execution. The scale and scatter indices live above the workspace. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I J : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
    [Fintype I] [Fintype J] {G : Network V E} {C : I → Finset V} {o : COO.Layered C J}
    {N B T L M w : ℕ} {u v : V} {δ c : ℝ} {s : Machine}

namespace Balance

def restoredBody : Workspace.Program :=
  .seq buildSolver (.seq checkAnswer (Expanded.report 34 35 59 17 19))

def withPreparation (prep : Workspace.Program) : Workspace.Program :=
  .seq Workspace.load (.seq prep restoredBody)

def restoredProgram : Workspace.Program := withPreparation install

set_option maxRecDepth 8192 in
theorem restoredProgram_size : restoredProgram.size < 2^14 := by decide +kernel

def restoredResult (G : Network V E) (u v : V) (c : ℝ) (z : Finset V × (↥(live G.cap) → ℝ)) :=
  let r := result G.solverGraph u v c z
  (r.1,r.2.1,List.ofFn (COO.flatten (G.restore (z.2 ∘ (orderPerm G.liveOrder).symm))))

def restoreFee (G : Network V E) := 32+19*Fintype.card ↥(live G.cap)+4*Fintype.card E

def queryFee (G : Network V E) := 8+restoreFee G

theorem restored_spec (dim : G.solverGraph.Dimensions C N) (depth : Fintype.card J ≤ B+2)
    (ne : u ≠ v) (hd : 0 < δ) (ready : Workspace.Ready w (stride N) s)
    (regs : get s = registers (stride N) (layoutArgs G.solverGraph C o N T L M u δ c))
    (data : Resident G.solverGraph C o u v (stride N) s)
    (extra : OutputsSlice s.mem (Expanded.start (stride N)) (Expanded.params G.liveIndex G.unitCap))
    (fit : Expanded.limit (stride N) (Fintype.card ↥(live G.cap)) (Fintype.card V)
      (Fintype.card E) < 2^w) :
    let A := G.solverGraph
    ∃ t, Clock.Checked w restoredBody s t
      (A.buildCost C B + (coreTime A C T L M+outputTime A) + restoreFee G)
      (A.buildCost C B + (coreSpace A C (stride N)+outputTime A) + restoreFee G) ∧
      RAMLib.Algebraic.slice 4 reportEnc w (restoredResult G u v c (A.fairSolve C u v T L M δ)) t := by
  obtain ⟨m,prep,h,factor,keep⟩ := buildSolver_spec dim depth ne ready regs data
  obtain ⟨z,run,g,ans,bit,high⟩ := checkAnswer_spec h ne hd factor
  obtain ⟨t,ret,out⟩ := Expanded.report_spec g.ready g.vertices g.edges bit ans.cutAt ans.flow
    (by decide) (Record.keepSlice extra (fun j le _ => (high j le).trans (keep j le))) fit
  refine ⟨t,((run.appendWithin ret).prepend prep).mono ?_ ?_,?_⟩
  · unfold outputTime restoreFee; omega
  · unfold outputTime restoreFee; omega
  rw [flatten_reindex G.liveOrder] at out
  unfold restoredResult
  rw [← G.restore_result]
  exact out

def restoredInputFrom (data : ℕ → Cells) (G : Network V E) (C : I → Finset V)
    (o : COO.Layered C J) (N T L M : ℕ) (u : V) (δ c : ℝ) :=
  encode (stride N) 32 (layoutArgs G.solverGraph C o N T L M u δ c)
    data ++ Expanded.params G.liveIndex G.unitCap

def restoredInput (G : Network V E) (C : I → Finset V) (o : COO.Layered C J)
    (N T L M : ℕ) (u v : V) (δ c : ℝ) :=
  restoredInputFrom (solverData G.solverGraph u v (queryCells o)) G C o N T L M u δ c

omit [DecidableEq V] in
/-- All terminals share the same header, owner array, graph and restoration
parameters. To retarget the encoded input, replace only cells 64 and 65. -/
theorem retarget (G : Network V E) (o : COO.Layered C J) (N T L M : ℕ)
    (u v x y : V) (δ c : ℝ) :
    let xs := restoredInput G C o N T L M u v δ c
    (xs.set 64 (.inl (Fintype.equivFin V x).val)).set 65 (.inl (Fintype.equivFin V y).val) =
      restoredInput G C o N T L M x y δ c := by
  let A := G.solverGraph
  have same : layoutArgs A C o N T L M u δ c = layoutArgs A C o N T L M x δ c := by
    funext j
    unfold layoutArgs tableHeader
    split <;> first | rfl | rw [owner_length,owner_length]
  let arg := layoutArgs A C o N T L M x δ c
  let d := solverData A u v (queryCells o)
  let f := Fintype.equivFin V
  have replace (p q r t : V) (i : ℕ) (z : Cell) (lt : i < 2)
      (eq : (keys (terminals p q)).set i z = keys (terminals r t)) :
      (encode (stride N) 32 arg (solverData A p q (queryCells o))).set (64+i) z =
        encode (stride N) 32 arg (solverData A r t (queryCells o)) := by
    have h := encode_set (args := arg) (data := solverData A p q (queryCells o)) (a := stride N)
      (h := 32) (page := 0) (k := i) z (by unfold stride; omega)
      (by simpa [solverData,keys] using lt)
    rw [Nat.zero_mul,Nat.add_zero] at h
    refine h.trans ?_
    apply congrArg (encode _ _ _)
    funext j
    cases j with
    | zero => rw [Function.update_self]; exact eq
    | succ j =>
      rw [Function.update_of_ne (by omega)]
      unfold solverData
      split <;> first | rfl | omega
  have first := replace u v x v 0 (.inl (f x).val) (by decide)
    (by simp [keys,List.ofFn_succ,terminals,f])
  have second := replace x v x y 1 (.inl (f y).val) (by decide)
    (by simp [keys,List.ofFn_succ,terminals,f])
  norm_num only at first second
  dsimp only [restoredInput,restoredInputFrom]
  unfold A at same
  rw [same,List.set_append_left _ _ (by rw [Workspace.length,stride]; omega)]
  change ((encode (stride N) 32 arg d).set 64 (.inl (f x).val) ++ _).set _ _ = _
  rw [first,List.set_append_left _ _ (by rw [Workspace.length,stride]; omega),second]

def RestoredRunOn (prep : Workspace.Program) (fee : ℕ) (xs : Cells)
    (G : Network V E) (C : I → Finset V)
    (N B w T L M : ℕ) (u v : V) (δ c : ℝ) :=
  let A := G.solverGraph
  let s := State.initList (M := real) (r := 24+64) (.inl 0) xs
  let out := reportEnc.encode (restoredResult G u v c (A.fairSolve C u v T L M δ))
  let cost := A.buildCost C B + A.fairCost C T L M + (fee+restoreFee G)
  InputFits (w+6) xs ∧ xs.length ≤ 452*N ∧
    (∃ j, ExecutesSlice (w+6) ((withPreparation prep).program 4) s out j ∧ j ≤ cost) ∧
    cost ≤ (buildRate B+solverRate w T L M)*N + (fee+restoreFee G) ∧
    ∀ fuel, Clock.Space (w+6) ((withPreparation prep).program 4) fuel s
      ((buildRate B+(6400+76*w))*N + (fee+restoreFee G))

def RestoredRunFrom (prep : Workspace.Program) (fee : ℕ) (data : ℕ → Cells)
    (G : Network V E) (C : I → Finset V) (o : COO.Layered C J)
    (N B w T L M : ℕ) (u v : V) (δ c : ℝ) :=
  RestoredRunOn prep fee (restoredInputFrom data G C o N T L M u δ c) G C N B w T L M u v δ c

def RestoredRun (G : Network V E) (C : I → Finset V) (o : COO.Layered C J)
    (N B w T L M : ℕ) (u v : V) (δ c : ℝ) :=
  RestoredRunFrom install 8 (solverData G.solverGraph u v (queryCells o)) G C o N B w T L M u v δ c

/-- A preparation routine may change the input pages and use extra scratch.
The solver needs the register bank, three resident slices and restoration data. -/
def Prepares (G : Network V E) (C : I → Finset V) (o : COO.Layered C J)
    (N w T L M : ℕ) (u v : V) (δ c : ℝ)
    (prep : Workspace.Program) (fee : ℕ) (data : ℕ → Cells) :=
  ∀ s : Machine, Workspace.Ready w (stride N) s →
    get s = registers (stride N) (layoutArgs G.solverGraph C o N T L M u δ c) →
    OutputsSlice s.mem 64 (pages (stride N) 32 data) →
    OutputsSlice s.mem (Expanded.start (stride N)) (Expanded.params G.liveIndex G.unitCap) →
    ∃ d, ExecWithin w prep s d fee ∧ get d = get s ∧
      Resident G.solverGraph C o u v (stride N) d ∧
      OutputsSlice d.mem (Expanded.start (stride N)) (Expanded.params G.liveIndex G.unitCap)

theorem restored_from {prep : Workspace.Program} {fee : ℕ} {data : ℕ → Cells}
    (dim : G.solverGraph.Dimensions C N)
    (wide : Cslib.WordRAM.logWidth 8 (Fintype.card E) ≤ w) (fit : 16*N < 2^w)
    (size : (ownerCells C u o).length < stride N) (depth : Fintype.card J ≤ B+2)
    (ne : u ≠ v) (hd : 0 < δ) (T L M : ℕ) (c : ℝ)
    (pcSize : (withPreparation prep).size < 2^14)
    (ok : 64+32*stride N < 2^(w+6) → ∀ i, Record.Valid (w+6) (data i))
    (pre : Prepares G C o N (w+6) T L M u v δ c prep fee data) :
    RestoredRunFrom prep fee data G C o N B w T L M u v δ c := by
  obtain ⟨hw,total⟩ := space_of_width wide
  have pc : (withPreparation prep).size < 2^(w+6) :=
    lt_of_lt_of_le pcSize (Nat.pow_le_pow_right (by decide) (by omega))
  have pos := dim.pos
  have count := dim.edges
  have vertices := dim.vertices
  have limit : Expanded.limit (stride N) (Fintype.card ↥(live G.cap)) (Fintype.card V)
      (Fintype.card E) < 2^(w+6) := by
    unfold Expanded.limit Expanded.offset Expanded.start stride
    rw [pow_add]; omega
  unfold Expanded.limit Expanded.offset Expanded.start at limit
  have room : 64+32*stride N < 2^(w+6) := by omega
  have valid := layoutArgs_valid dim room size T L M δ c
  have len : (restoredInputFrom data G C o N T L M u δ c).length =
      64+32*stride N+3+Fintype.card ↥(live G.cap) := by
    rw [restoredInputFrom,List.length_append,Workspace.length,Expanded.params,
      List.length_cons,List.length_cons,index_length]
    omega
  let A := G.solverGraph
  obtain ⟨⟨j,run,cost⟩,mem⟩ := loaded_with_tail (body := .seq prep restoredBody) (h := 32)
    (data := data) (tail := Expanded.params G.liveIndex G.unitCap)
    (b := A.buildCost C B + (coreTime A C T L M+outputTime A) + (fee+restoreFee G))
    (B := A.buildCost C B + (coreSpace A C (stride N)+outputTime A) + (fee+restoreFee G))
    (enc := reportEnc) (ret := 4) (result := restoredResult G u v c (A.fairSolve C u v T L M δ))
    pc room valid (by
      intro s ready regs stored extra
      obtain ⟨d,write,bank,resident,params⟩ := pre s ready regs stored extra
      obtain ⟨t,go,out⟩ := restored_spec dim depth ne hd (ready.keep bank)
        (bank.trans regs) resident params limit
      exact ⟨t,(go.prepend write).mono (by dsimp [A]; omega) (by dsimp [A]; omega),out⟩)
  refine ⟨⟨by omega,?_⟩,by rw [len,stride]; omega,⟨j,run,?_⟩,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact (Workspace.fits room (by decide : 32 ≤ 32) valid
        (fun i _ => ok room i)).2 x h
    simp only [Expanded.params,index_cells,List.mem_cons,List.mem_ofFn] at h
    rcases h with rfl | rfl | rfl | ⟨i,rfl⟩
    · exact decide_eq_true (by omega : Fintype.card E < 2^(w+6))
    · rfl
    · exact decide_eq_true (by omega : Fintype.card ↥(live G.cap) < 2^(w+6))
    exact decide_eq_true ((G.liveIndex i).isLt.trans (by omega : Fintype.card E < 2^(w+6)))
  · unfold fairCost
    exact cost.trans (by dsimp [A]; omega)
  · rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (dim.buildCost B) (dim.fairCost T fit L M)) le_rfl
  intro fuel j le t e
  obtain ⟨W,bound,fr⟩ := mem fuel j le t e
  refine ⟨W,bound.trans ?_,fr⟩
  rw [Nat.add_mul]
  have := dim.buildCost B
  have := fairSpace_le dim fit
  dsimp [A]
  omega

theorem restored_program (dim : G.solverGraph.Dimensions C N)
    (wide : Cslib.WordRAM.logWidth 8 (Fintype.card E) ≤ w) (fit : 16*N < 2^w)
    (size : (ownerCells C u o).length < stride N) (depth : Fintype.card J ≤ B+2)
    (ne : u ≠ v) (hd : 0 < δ) (T L M : ℕ) (c : ℝ) :
    RestoredRun G C o N B w T L M u v δ c := by
  refine restored_from dim wide fit size depth ne hd T L M c restoredProgram_size
    (fun room i => solverData_valid dim room (queryOwners o) u v i) ?_
  intro s ready _ stored extra
  have fits : (queryCells o).length < stride N := by
    rw [query_length]; rwa [owner_length] at size
  obtain ⟨idx,owners,graph⟩ := solverData_loaded dim fits stored (by decide)
  obtain ⟨d,write,resident,frame⟩ := install_spec ready idx owners graph
  exact ⟨d,write,frame.regs,resident,Record.keepSlice extra fun j le _ => (frame.before le_rfl).high j le⟩

end Balance

/-- One machine run through halt, including validation and restoration.
Only the header, the input pages and the restoration parameters carry data. -/
def RestoredRunFor (G : Network V E) (C : I → Finset V) (o : COO.Layered C J)
    (u v : V) (Y : ℕ) (ε : ℝ) :=
  let b := G.autoBits
  let w := max (fairWidth b) (Cslib.WordRAM.logWidth 8 (Fintype.card E))
  let N := (b+4)*G.solverGraph.regionSize Finset.univ+3
  Balance.RestoredRun G C o N b w
    (iterations b (2^56*b^7) Y) b (stages b Y) u v (1/(precision b Y : ℝ)) (1+ε)

def RestoredFlowRun (G : Network V E) (ps : List (V → V)) (u v : V) (Y : ℕ) (ε : ℝ) :=
  G.RestoredRunFor (testsAt ps) (finalLayers ps) u v Y ε

theorem restored_run_for (G : Network V E)
    (dim : G.solverGraph.Dimensions C ((G.autoBits+4)*G.solverGraph.regionSize Finset.univ+3))
    (size : (Balance.ownerCells C u o).length <
      Balance.stride ((G.autoBits+4)*G.solverGraph.regionSize Finset.univ+3))
    (depth : Fintype.card J ≤ G.autoBits+2)
    (ne : u ≠ v) {Y : ℕ} (positive : 0 < Y) (ε : ℝ) :
    G.RestoredRunFor C o u v Y ε := by
  let b := G.autoBits
  have g := G.normalized_input.reindex (orderPerm G.liveOrder)
  have pos : 0 < b := g.pos
  apply Balance.restored_program dim (le_max_right ..) _ size depth ne
  · unfold precision; positivity
  exact lt_of_lt_of_le (g.room _) (Nat.pow_le_pow_right (by decide) (le_max_left ..))

theorem restored_flow_run_of_length (G : Network V E) {ps : List (V → V)}
    (len : ps.length = G.autoBits+1) (ne : u ≠ v) {Y : ℕ} (positive : 0 < Y) (ε : ℝ) :
    G.RestoredFlowRun ps u v Y ε := by
  let b := G.autoBits
  have dim := final_dimensions G.solverGraph (ps := ps) (b := b)
    (by rw [memberships_eq,Finset.card_univ,len])
  exact G.restored_run_for dim (owner_final _ len _)
    (by rw [Fintype.card_fin,len]; omega) ne positive ε

theorem restored_flow_run (G : Network V E) (tape : G.Sample) (ne : u ≠ v) {Y : ℕ} (positive : 0 < Y) (ε : ℝ) :
    G.RestoredFlowRun (G.sampled tape) u v Y ε :=
  G.restored_flow_run_of_length (by simp only [sampled,partitions,levels_length,generate_length]) ne positive ε

def ValidatedAnswer (G : Network V E) (C : I → Finset V)
    (u v : V) (Y : ℕ) (ε : ℝ) :=
  let b := G.autoBits
  let z := G.solverGraph.fairAlgorithm C u v b (2^56*b^7) Y
  let f := G.restore (z.2 ∘ (orderPerm G.liveOrder).symm)
  let q := G.sent z.1 f
  Balance.restoredResult G u v (1+ε) z =
    (1,List.ofFn (COO.flatten (Balance.indicator z.1)),List.ofFn (COO.flatten f)) ∧
  G.Fair u v (1+ε) z.1 f ∧ G.ApproxMax u v ε q f ∧ G.cut z.1 ≤ (1+ε)*q

def RestoredAnswerFor (G : Network V E) (C : I → Finset V) (o : COO.Layered C J)
    (u v : V) (Y : ℕ) (ε : ℝ) :=
  G.RestoredRunFor C o u v Y ε ∧ G.ValidatedAnswer C u v Y ε

def RestoredAnswer (G : Network V E) (ps : List (V → V)) (u v : V) (Y : ℕ) (ε : ℝ) :=
  G.RestoredAnswerFor (testsAt ps) (finalLayers ps) u v Y ε

theorem AllFlowsAlong.restored {ps : List (V → V)}
    (h : G.AllFlowsAlong ps (orderPerm G.liveOrder)) (len : ps.length = G.autoBits+1)
    (ne : u ≠ v) {Y : ℕ} (pos : 0 < Y) {ε : ℝ} (he : 0 < ε) (hi : ε ≤ 1) (inv : 1/ε ≤ Y) :
    G.RestoredAnswer ps u v Y ε := by
  obtain ⟨_,ok,answer⟩ := h u v ne Y pos ε he hi inv
  unfold RestoredAnswer RestoredAnswerFor ValidatedAnswer
  refine ⟨G.restored_flow_run_of_length len ne pos ε,?_,answer⟩
  simp only [Balance.restoredResult,Balance.result,solverGraph,ok,ite_true]

theorem Certificate.restored {H : ℕ} {tape : G.Sample} (h : G.Certificate H tape)
    (ne : u ≠ v) {Y : ℕ} (pos : 0 < Y) {ε : ℝ} (he : 0 < ε) (hi : ε ≤ 1) (inv : 1/ε ≤ Y) :
    G.RestoredAnswer (G.sampled tape) u v Y ε :=
  h.compacted.restored (by simp only [sampled,partitions,levels_length,generate_length]) ne pos he hi inv

end GraphAlgorithms.Congestion.Network
