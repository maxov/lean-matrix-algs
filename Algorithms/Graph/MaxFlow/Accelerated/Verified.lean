import Algorithms.Graph.MaxFlow.Accelerated.Template
import Algorithms.Graph.MaxFlow.Fixed.Verified

/-! A single randomized program from the original graph, terminal indices
and one real tolerance. No sample, partition, scale, solver coefficient or
iteration count is supplied by the caller. The success event requires a
feasible full flow and a cut certifying the approximation in original units. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Accelerated
open MatrixAlgorithms RAMLib RAMLib.Online
open Parameters (time one_le_time width_mono)
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Network V E) {r : ℕ}
local notation "N" => Fintype.card V
local notation "A" => Fintype.card (Subtype (· ∈ live G.cap))
local notation "B" => G.autoBits
local notation "M" => Fintype.card E
local notation "S" => N+M+2^B

def clock (i n m k b : ℕ) (ε : ℝ) :=
  Fixed.collectTime m b + (15*signCount b n+2 + (time (n+m+2^b) i * solveTime n m k b ε+1))

def extra (n m k b y : ℕ) :=
  32+(4*y.log2+407)+stageTime n k (b+1)+pageTime n k (b+1)+138+(48+7*n+19*k+4*m)

def Correct (code : Flat.Program r) (w T : ℕ) (G : Network V E) (u v : V) (ε : ℝ) :=
  Fixed.CorrectFor code w T G u v ε (Result G u v ε)

theorem clock_bound (i : ℕ) (ε : ℝ) :
    let y := Setup.inverse ε
    clock i N M A B ε + 9 ≤ time (S) i *
      (2^560*B^51*(N+2*M+1) + extra N M A B y + work N A B y) := by
  have log : (Setup.inverse ε).log2 = Setup.exponent ε := by
    simp only [Setup.inverse,Nat.log2_eq_log_two,Nat.log_pow Nat.one_lt_two]
  let U := Fixed.collectTime M B + 15*signCount B N+12
  have charge : U+solveTime N M A B ε ≤ 2^560*B^51*(N+2*M+1) +
      extra N M A B (Setup.inverse ε) + work N A B (Setup.inverse ε) := by
    have base := G.approximator_time
    simp only [U,Fixed.collectTime,solveTime,finishTime,configCost,extra,approxTime,
      inputTime,log] at base ⊢
    omega
  have le : U ≤ time (S) i * U := Nat.le_mul_of_pos_left _ one_le_time
  apply le_trans _ (Nat.mul_le_mul_left _ charge)
  rw [Nat.mul_add]
  unfold clock U at *
  omega

theorem verified : ∃ (r : ℕ) (code : Flat.Program r) (D i : ℕ),
    ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : Network V E) (s t : V) (ε : ℝ), s ≠ t → 0 < ε → ε ≤ 1 →
    let n := Fintype.card V
    let m := Fintype.card E
    let k := Fintype.card ↥(live G.cap)
    let b := G.autoBits
    let y := Setup.inverse ε
    let size := n+m+2^b
    let T := clock i n m k b ε
    Correct code (D*(size.log2+1)) T G s t ε ∧
    1/ε ≤ y ∧ (y : ℝ) < 2/ε ∧
    T+9 ≤ (size.log2+2)^i * (2^560*b^51*(n+2*m+1) + extra n m k b y + work n k b y) ∧
    signCount b n ≤ 6193152*b^4*n := by
  obtain ⟨r,i,P,compiled⟩ := Fixed.Driver.exists_compiled_for Compile.template
  obtain ⟨j,address⟩ := Compile.space
  obtain ⟨D,fit⟩ := P.resources (i+j)
  refine ⟨r,P.list,D,i,?_⟩
  intro V E _ _ _ _ G s t ε ne pos hi
  have np : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  obtain ⟨large,scale,code⟩ := fit G
  obtain ⟨initial,graph,_⟩ := Fixed.room G large
  have high := address G np _ ((width_mono (Nat.le_add_left ..)).trans scale)
  refine ⟨?_,Setup.inverse_ge ε,Setup.inverse_lt pos hi,clock_bound G i ε,
    signCount_le G.normalized_input.pos _⟩
  refine P.correctFor (duration := solveTime (Fintype.card V) (Fintype.card E)
    (Fintype.card ↥(live G.cap)) G.autoBits ε) (goal := Result G s t ε)
    compiled np initial ((width_mono (Nat.le_add_right ..)).trans scale) graph code ?_
  intro before y x raw state input
  rw [Compile.program_eq]
  exact solve_spec ne pos hi raw state input high

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Accelerated
