import Algorithms.Graph.FairFlow.Theory.Generate
import Algorithms.Graph.FairFlow.Theory.Dimensions
import Algorithms.Graph.Congestion.Apply

/-! Machine executions with the encoded sparse matrix and vector as
inputs. Each count includes initialization of the output and halt. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {I : Type} [Fintype I] (G : Network V E) (C : I → Finset V) (w : ℕ)
open MatrixAlgorithms

structure BalanceRuns : Prop where
  net : ∀ f, Multiply G.incidenceTable w (COO.flatten f) (COO.flatten (G.net f))
    (4*Fintype.card V + 32*Fintype.card E + 25)
  gradient : ∀ p, Multiply G.incidenceTable.swap w (COO.flatten p) (COO.flatten (G.gradient p))
    (36*Fintype.card E + 25)
  readout : ∀ d, Multiply (G.balanceTable C) w (COO.flatten d) (signedVector (G.readout C d))
    (8*Fintype.card I + 32*testEntries C + 25)
  prices : ∀ y, Multiply (G.balanceTable C).swap w (signedVector y) (COO.flatten (G.prices C y))
    (4*Fintype.card V + 32*testEntries C + 25)

variable {G C w} {b N : ℕ}

theorem Dimensions.kernels (h : G.Dimensions C N) (wide : 8 ≤ w) (fit : 16*N < 2^w) :
    G.BalanceRuns C w := by
  obtain ⟨n,m,k,z,p⟩ := h
  have arcs : Fintype.card (E × Bool) = Fintype.card E * 2 := by simp
  have rows : Fintype.card (I × Bool) = Fintype.card I * 2 := by simp
  have entries := balance_size C
  constructor
  · intro f
    have r := multiply G.incidenceTable (COO.flatten f) wide (by omega)
    rw [G.incidence_net] at r
    convert r using 1
    omega
  · intro x
    have r := multiply G.incidenceTable.swap (COO.flatten x) wide (by omega)
    rw [COO.matrix_swap,G.incidence_gradient] at r
    convert r using 1
    omega
  · intro d
    have r := multiply (G.balanceTable C) (COO.flatten d) wide (by omega)
    rw [G.balance_readout] at r
    convert r using 1
    omega
  intro y
  have r := multiply (G.balanceTable C).swap (signedVector y) wide (by omega)
  rw [COO.matrix_swap,G.balance_prices] at r
  convert r using 1
  omega


theorem Ready.balanceRuns {U A : Finset V} {c : Option Bool → V → ℝ}
    {nn : ∀ i v, v ∈ U → 0 ≤ c i v} {ps : List (V → V)} {K : ℝ}
    (h : G.Ready U c nn ps K ((b+4)*G.regionSize A+3)) (g : G.Input b) :
    (G.compact U c nn).BalanceRuns (fun i : ↥(family U (levels id ps)) => i.val)
      (fairWidth b) :=
  h.dimensions.kernels (by unfold fairWidth; omega) (g.room A)

theorem Input.balanceRuns [DecidableEq E] (g : G.Input b) :
    SC.risk (fun u : Tape V b (confidence b b) =>
      let ps := G.partitions b u
      G.computedCalls b u ∧ G.Approximates ps (qualityBound b (confidence b b)) ∧
        G.BalanceRuns (testsAt ps) (fairWidth b)) ≤ 1/2^b := by
  apply le_trans _ g.computed
  apply SC.risk_mono
  rintro u ⟨ok,size,good,_⟩
  exact ⟨ok,good,(final_dimensions G size).kernels (by unfold fairWidth; omega) (g.room _)⟩

end GraphAlgorithms.Congestion.Network
