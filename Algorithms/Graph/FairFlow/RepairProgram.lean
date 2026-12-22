import Algorithms.Graph.FairFlow.PassProgram
import Algorithms.Graph.FairFlow.RepairInput

/-! One output slice for all residual games and the final exact correction. The memory bound is uniform in both loop counts. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {L : ℕ} {c κ : ℝ}

variable [DecidableEq E]

def correction := wrap repair 35 6

def RepairRun (G : Network V E) (C : I → Finset V) (N w T L : ℕ) (κ : ℝ) (d : V → ℝ) :=
  let xs := repairInput G C N T L κ d
  let s := State.initList (M := real) (r := 24+64) (.inl 0) xs
  let out := vectorEnc.encode (List.ofFn (COO.flatten (G.repairFlow C T L d κ)))
  InputFits w xs ∧ xs.length ≤ 256*N ∧
    (∃ j, ExecutesSlice w (correction.program 0) s out j ∧ j ≤ G.repairCost C T L) ∧
    ∀ fuel, Clock.Space w (correction.program 0) fuel s (1760*N)

omit [DecidableEq E] in
theorem repairSpace_le (dim : G.Dimensions C N) :
    repairSpace G C (stride N)+131 ≤ 1760*N := by
  have := space_le dim
  have := dim.pos
  have := dim.vertices
  have := dim.edges
  have := (tree_size G).2
  rw [repairSpace,setupTime,extra,finishTime,walkTime,searchSteps,Fintype.card_prod,Fintype.card_bool]
  have stride_le : stride N ≤ 12*N := by unfold stride; omega
  omega

theorem repair_program (dim : G.Dimensions C N) (wide : 8 ≤ w) (fit : 16*N < 2^w)
    (T L : ℕ) (κ : ℝ) (d : V → ℝ) : RepairRun G C N (w+6) T L κ d := by
  have pc : correction.size < 2^(w+6) :=
    lt_of_lt_of_le (by decide : correction.size < 2^14)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have pos := dim.pos
  have room : 64+32*stride N < 2^(w+6) := by
    rw [pow_add,stride]; omega
  have len : (repairInput G C N T L κ d).length ≤ 256*N := by
    rw [repairInput,Workspace.length,stride]
    omega
  obtain ⟨run,mem⟩ := wrap_spec (body := repair) (p := 35) (i := 6) (h := 16)
    (data := repairData G C N d) (b := repairTime G C T L) (B := repairSpace G C (stride N))
    (x := COO.flatten (G.repairFlow C T L d κ)) pc room (repairArgs_valid dim room T L κ) (by
      intro s ready regs pages
      obtain ⟨h,src,k,inv⟩ := repairLoaded dim ready regs pages
      obtain ⟨t,run,done,out,_⟩ := repair_spec h k inv src
      exact ⟨t,run,done.ready,done.edges,out⟩)
  refine ⟨repairInput_fits dim room T L κ d,len,run,?_⟩
  intro fuel j le t e
  obtain ⟨W,size,fr⟩ := mem fuel j le t e
  exact ⟨W,size.trans (repairSpace_le dim),fr⟩

theorem exact_program {K : ℝ} (dim : G.Dimensions C N) (wide : 8 ≤ w) (fit : 16*N < 2^w)
    (ctrl : G.Controls C K) (ht : 0 < T) (rate : 4*K ≤ T)
    (ratio : G.Ratio L) (pos : 0 < κ) (feas : G.Routes d κ) :
    let f := G.repairFlow C T L d κ
    RepairRun G C N (w+6) T L κ d ∧ G.net f = d ∧ G.Bounded f (3*κ) :=
  ⟨repair_program dim wide fit T L κ d,ctrl.repair ht rate ratio pos feas⟩

end GraphAlgorithms.Congestion.Network.Balance
