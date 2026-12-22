import Algorithms.Graph.FairFlow.Theory.RoundCost
import Algorithms.Graph.FairFlow.PassInput

/-! A single execution of the residual game, from packed inputs to the final average vector. Even the transient storage bound is independent of the iteration count. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}

def program := wrap solve 35 21

def Run (G : Network V E) (C : I → Finset V) (N w T : ℕ) (d : V → ℝ) :=
  let xs := input G C T N d
  let s := State.initList (M := real) (r := 24+64) (.inl 0) xs
  let out := vectorEnc.encode (List.ofFn (COO.flatten (G.onePass C T d)))
  InputFits w xs ∧ xs.length ≤ 136*N ∧
    (∃ j, ExecutesSlice w (program.program 0) s out j ∧ j ≤ G.passCost C T) ∧
    ∀ fuel, Clock.Space w (program.program 0) fuel s (944*N)

omit [DecidableEq V] in
theorem space_le (dim : G.Dimensions C N) :
    space G C (stride N)+131 ≤ 944*N := by
  have := turn_le dim
  have := dim.pos
  have := dim.edges
  have := dim.rows
  unfold space initTime stride
  omega

theorem pass_program (dim : G.Dimensions C N) (wide : 8 ≤ w) (fit : 16*N < 2^w)
    (T : ℕ) (d : V → ℝ) : Run G C N (w+6) T d := by
  have pc : program.size < 2^(w+6) :=
    lt_of_lt_of_le (by decide : program.size < 2^14)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have pos := dim.pos
  have room : 64+32*stride N < 2^(w+6) := by
    rw [pow_add,stride]; omega
  have len : (input G C T N d).length ≤ 136*N := by
    rw [input,Workspace.length,stride]
    omega
  obtain ⟨run,mem⟩ := wrap_spec (body := solve) (p := 35) (i := 21) (h := 6) (data := data G C d)
    (b := time G C T) (B := space G C (stride N)) (x := COO.flatten (G.onePass C T d))
    pc room (args_valid dim room T) (by
      intro s ready regs pages
      obtain ⟨h,src⟩ := loaded dim ready regs pages
      obtain ⟨t,run,done,_,out,_⟩ := solve_spec h src
      exact ⟨t,run,done.ready,done.edges,out⟩)
  refine ⟨input_fits dim room T d,len,run,?_⟩
  intro fuel j le t e
  obtain ⟨W,size,fr⟩ := mem fuel j le t e
  exact ⟨W,size.trans (space_le dim),fr⟩

theorem route_program (dim : G.Dimensions C N) (wide : 8 ≤ w) (fit : 16*N < 2^w)
    (feas : G.Routes d 1) (pos : 0 < T) :
    let f := G.onePass C T d
    Run G C N (w+6) T d ∧ G.passCost C T ≤ gameRate w T*N ∧
      G.Bounded f 1 ∧ G.Small C (d-G.net f) (2*(1/T)) :=
  ⟨pass_program dim wide fit T d,dim.passCost fit T,onePass_spec C feas pos⟩

end GraphAlgorithms.Congestion.Network.Balance
