import Algorithms.Matrix.Workspace.Report
import Algorithms.Graph.FairFlow.Validate
import Algorithms.Graph.FairFlow.FairInput
import Algorithms.Graph.FairFlow.Theory.Bill
import Algorithms.Graph.FairFlow.RepairProgram

/-! A single RAM execution from prepared fair-cut data to the validation bit, cut mask and edge flow. The peak space bound holds at every prefix, independently of all three loop counts. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {u v : V} {S : Finset V} {r b : ℝ} {p : V → ℝ}

variable {δ : ℝ} {M L : ℕ}

variable {c : ℝ} [DecidableEq E]

def checkAnswer : Workspace.Program := .seq fairCore validate

def fairBody : Workspace.Program := .seq checkAnswer (report 34 35 59 17 19)

def fairProgram : Workspace.Program := .seq Workspace.load fairBody

def result (G : Network V E) (u v : V) (c : ℝ) (z : Finset V × (E → ℝ)) : ℝ × List ℝ × List ℝ :=
  (if G.accepts u v c z.1 z.2 then 1 else 0,
    List.ofFn (COO.flatten (indicator z.1)), List.ofFn (COO.flatten z.2))

/-- Validate the resident answer before choosing how to export its flow. -/
theorem checkAnswer_spec (h : Instance G C T L M w a u v δ s) (ne : u ≠ v)
    (hd : 0 < δ) (factor : get s 44 = .inr c) :
    let z := G.fairSolve C u v T L M δ
    ∃ t, Clock.Checked w checkAnswer s t (coreTime G C T L M+validationTime G)
      (coreSpace G C a+validationTime G) ∧ Inputs G C T w a t ∧ Answer G a u v z.1 z.2 t ∧
      get t 59 = .inr (if G.accepts u v c z.1 z.2 then 1 else 0) ∧
      ∀ j, 64+32*a ≤ j → t.mem j = s.mem j := by
  obtain ⟨m,run,k,ans,e,high⟩ := fairCore_spec h ne hd
  obtain ⟨z,check,l,bit⟩ := validate_spec k ans (e.trans factor)
  have g := k.band l (by decide) (by decide)
  exact ⟨z,run.appendWithin check,g,ans.keep l,bit,fun j le => (l.high j le).trans (high j le)⟩

theorem fairBody_spec (h : Instance G C T L M w a u v δ s) (ne : u ≠ v)
    (hd : 0 < δ) (factor : get s 44 = .inr c) :
    ∃ t, Clock.Checked w fairBody s t (coreTime G C T L M+outputTime G)
      (coreSpace G C a+outputTime G) ∧
      RAMLib.Algebraic.slice 4 reportEnc w (result G u v c (G.fairSolve C u v T L M δ)) t ∧
      ∀ j, 64+32*a ≤ j → t.mem j = s.mem j := by
  obtain ⟨z,run,g,ans,bit,high⟩ := checkAnswer_spec h ne hd factor
  obtain ⟨t,ret,out,keep⟩ := report_spec g.ready g.vertices g.edges bit ans.cutAt ans.flow (by decide)
  refine ⟨t,(run.appendWithin ret).mono ?_ ?_,out,?_⟩
  · simp [outputTime,Nat.add_assoc]
  · simp [outputTime,Nat.add_assoc]
  intro j le
  exact (keep j (by change 64+19*a ≤ j; omega)).trans (high j le)

omit [DecidableEq E] in
theorem fairSpace_le (dim : G.Dimensions C N) (fit : 16*N < 2^w) :
    coreSpace G C (stride N)+outputTime G+129 ≤ (6400+76*w)*N := by
  have ex := dim.exchangeTime fit
  have rep := repairSpace_le dim
  obtain ⟨n,m,k,z,p⟩ := dim
  unfold coreSpace seriesSpace refineSpace refineStepSpace probeSpace playSpace startTime seedTime
    initTime prepareTime dischargeSpace demandTime changeTime outputTime validationTime
  rw [Nat.add_mul,Nat.mul_assoc] at ex ⊢
  unfold stride at *
  omega

set_option maxRecDepth 8192 in
theorem fairProgram_size : fairProgram.size < 2^14 := by decide +kernel


def FairRun (G : Network V E) (C : I → Finset V) (N w T L M : ℕ) (u v : V) (δ c : ℝ) :=
  let xs := fairInput G C N T L M u v δ c
  let s := State.initList (M := real) (r := 24+64) (.inl 0) xs
  let out := reportEnc.encode (result G u v c (G.fairSolve C u v T L M δ))
  InputFits (w+6) xs ∧ xs.length ≤ 268*N ∧
    (∃ j, ExecutesSlice (w+6) (fairProgram.program 4) s out j ∧ j ≤ G.fairCost C T L M) ∧
    G.fairCost C T L M ≤ solverRate w T L M*N ∧
    ∀ fuel, Clock.Space (w+6) (fairProgram.program 4) fuel s ((6400+76*w)*N)

theorem fair_program (dim : G.Dimensions C N) (wide : 8 ≤ w) (fit : 16*N < 2^w)
    (ne : u ≠ v) (hd : 0 < δ) (T L M : ℕ) (c : ℝ) : FairRun G C N w T L M u v δ c := by
  have pc : fairProgram.size < 2^(w+6) :=
    lt_of_lt_of_le fairProgram_size (Nat.pow_le_pow_right (by decide) (by omega))
  have pos := dim.pos
  have room : 64+32*stride N < 2^(w+6) := by
    rw [pow_add,stride]; omega
  have len : (fairInput G C N T L M u v δ c).length ≤ 268*N := by
    rw [fairInput,Workspace.length,stride]
    omega
  obtain ⟨run,mem⟩ := loaded_program (body := fairBody) (h := 17) (data := fairData G C N u v)
    (b := coreTime G C T L M+outputTime G) (B := coreSpace G C (stride N)+outputTime G)
    (enc := reportEnc) (ret := 4) (result := result G u v c (G.fairSolve C u v T L M δ))
    pc room (fairArgs_valid dim room T L M δ c) (by
      intro s ready regs stored
      obtain ⟨h,factor⟩ := fairLoaded dim ready regs stored
      obtain ⟨t,go,out,_⟩ := fairBody_spec h ne hd factor
      exact ⟨t,go,out⟩)
  refine ⟨fairInput_fits dim room T L M u v δ c,len,run,dim.fairCost T fit L M,?_⟩
  intro fuel j le t e
  obtain ⟨W,size,fr⟩ := mem fuel j le t e
  exact ⟨W,size.trans (fairSpace_le dim fit),fr⟩

end GraphAlgorithms.Congestion.Network.Balance
