import Algorithms.Graph.MaxFlow.Stage

/-! Finish the solve on resident pages. Load the header, install the
singleton source, run the fair solver, validate the candidate and return
the cut and signed flow in the original edge order and capacity units. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Indexed
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open LevelOrder Balance
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Network V E} {u v : V} {ps : List (V → V)} {w r D T L M : ℕ} {δ c : ℝ} {s : Machine}
local notation "N" => Fintype.card V
local notation "A" => Fintype.card (Subtype (· ∈ live G.cap))
local notation "B" => G.autoBits
local notation "P" => COO.height (Fintype.card E)-1

def enter : Workspace.Program := .seq (.op (.const 0 (.word 0))) (.seq Workspace.load install)

def finish : Workspace.Program := .seq enter restoredBody

def finishTime (m k b D T L M : ℕ) :=
  1+129+8+(buildRate b+solverRate (fairWidth b) T L M)*D+(32+19*k+4*m)

theorem enter_spec (len : ps.length = B+1)
    (dim : G.solverGraph.Dimensions (tests ps) D) (data : Pages G u v ps D T L M δ c s)
    (fit : Expanded.limit (stride D) A N (Fintype.card E) < 2^w) :
    ∃ z, ExecWithin w enter s z (1+(129+8)) ∧ Workspace.Ready w (stride D) z ∧
      get z = registers (stride D) (layoutArgs G.solverGraph (tests ps) (layers ps)
        D T L M u δ c) ∧ Resident G.solverGraph (tests ps) (layers ps) u v (stride D) z ∧
      ∀ j, 64+32*stride D ≤ j → z.mem j = s.mem j := by
  have size := dim.owner_space u (layers ps) (Fintype.card_prod ..)
  have room : 64+32*stride D < 2^w := by
    unfold Expanded.limit Expanded.offset Expanded.start at fit
    omega
  obtain ⟨config,term⟩ := splitCells data.config
  rw [head_eq (u := u) len] at config
  rw [head,List.length_ofFn,zero_add] at term
  have args := layoutArgs_valid dim room size T L M δ c
  let x := s.set 0 (.inl 0)
  obtain ⟨d,load,ready,regs,_,mem⟩ := load_preserves (s := x) (h := 0) (data := fun _ => []) rfl
    (by simp only [encode,pages,zero_mul,List.ofFn_zero,List.append_nil]; exact config) room args
  have idx : Packed (stride D) d 0 (keys (terminals u v)) := by
    refine ⟨by simp [keys,stride],?_⟩
    rw [mem,show base (stride D) 0 = 64 by simp [base]]
    exact term
  have labels : Packed (stride D) d 1 (queryCells (layers ps)) :=
    ⟨data.owners.size,by rw [mem]; exact data.owners.data⟩
  have graph : Packed (stride D) d 2 G.solverGraph.indexed.cells :=
    ⟨data.graph.size,by rw [mem]; exact data.graph.data⟩
  obtain ⟨z,install,live,frame⟩ := install_spec ready idx labels graph
  have zero := exec_word (s := s) (dst := 0) (Nat.two_pow_pos w)
  exact ⟨_,zero.within.seq (load.within.seq install),ready.keep frame.regs,frame.regs.trans regs,
    live,fun j lo => ((frame.before le_rfl).high j lo).trans (congrFun mem j)⟩

theorem finish_spec (len : ps.length = B+1)
    (dim : G.solverGraph.Dimensions (tests ps) D) (small : 16*D < 2^fairWidth B)
    (data : Pages G u v ps D T L M δ c s) (ne : u ≠ v) (hd : 0 < δ)
    (fit : Expanded.limit (stride D) A N (Fintype.card E) < 2^w) :
    ∃ t, ExecWithin w finish s t (finishTime (Fintype.card E) A B D T L M) ∧
      RAMLib.Algebraic.slice 4 reportEnc w
        (restoredResult G u v c (G.solverGraph.fairSolve (tests ps) u v T L M δ)) t := by
  obtain ⟨z,go,ready,regs,live,keep⟩ := enter_spec len dim data fit
  have depth : Fintype.card (Fin ps.length) ≤ B+2 := by rw [Fintype.card_fin,len]; omega
  obtain ⟨t,run,out⟩ := restored_spec dim depth ne hd ready regs live
    (Record.keepSlice data.params fun j lo _ => keep j lo) fit
  refine ⟨t,(go.seq run.within).mono ?_,out⟩
  have bill := dim.fairCost T small L M
  have prep := dim.buildCost B
  rw [finishTime,Nat.add_mul (buildRate _)]
  unfold fairCost at bill
  unfold restoreFee
  omega

def post (n m k b r q D : ℕ) : Workspace.Program :=
  .seq (stage n k (b+1) (COO.height m-1+2) q r)
    (.seq (loadPages r n k (b+1) (stride D)) finish)

def postTime (n m k b D T L M : ℕ) :=
  stageTime n k (b+1) + (pageTime n k (b+1) + finishTime m k b D T L M)

theorem post_spec (len : ps.length = B+1)
    (dim : G.solverGraph.Dimensions (tests ps) D) (small : 16*D < 2^fairWidth B)
    (input : OutputsSlice s.mem r (request G u v D T L M δ c))
    (data : OutputsSlice s.mem ((P)+2) (compactData G))
    (rows : OutputsSlice s.mem G.hierarchyBase (ps.flatMap (Refinement.row (Fintype.equivFin V))))
    (ne : u ≠ v) (hd : 0 < δ)
    (past : G.tableStart ≤ r) (low : G.hierarchyBase+(B+1)*N ≤ r)
    (sep : Expanded.limit (stride D) A N (Fintype.card E) ≤ r)
    (room : endAt r N A (B+1) < 2^w) :
    ∃ t, ExecWithin w (post N (Fintype.card E) A B r G.hierarchyBase D) s t
      (postTime N (Fintype.card E) A B D T L M) ∧
      RAMLib.Algebraic.slice 4 reportEnc w
        (restoredResult G u v c (G.solverGraph.fairSolve (tests ps) u v T L M δ)) t := by
  have top : r < 2^w := by unfold endAt ownerBase at room; omega
  have hm : Fintype.card E < 2^w := by unfold Expanded.limit at sep; omega
  obtain ⟨d,prep,saved,_⟩ := stage_spec len input data rows past low hm room
  obtain ⟨e,read,resident,_⟩ := loadPages_spec len dim saved sep room
  obtain ⟨t,run,out⟩ := finish_spec len dim small resident ne hd (sep.trans_lt top)
  exact ⟨_,prep.seq (read.seq run),out⟩

end GraphAlgorithms.Congestion.Network.MaxFlow
