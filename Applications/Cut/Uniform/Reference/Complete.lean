import Applications.Cut.Uniform.Reference.Answer
import Applications.Cut.Uniform.Reference.PlayBudget

/-! One fair-bit RAM execution through the final halt. A fault, a
timeout or a return without the specified mask counts as failure. -/
noncomputable section
namespace UniformCut.RAM.Hierarchy
open GraphAlgorithms Work Sides RAMLib RAMLib.Online RAMLib.Online.Flat Cslib
open GraphAlgorithms.Congestion.Network (start25)
variable {n m : ℕ} (G : GraphAlgorithms.Graph n m)
local notation "vs" => List.finRange n
local notation "es" => List.finRange m
local notation "Net" => Congestion.Network (Fin n) (Fin m)
local notation "N" => Fintype.card (Fin n)
local notation "M" => Fintype.card (Fin m)

set_option exponentiation.threshold 4096 in
theorem totalTime_le {H : Net} (hn : 2 ≤ n) (density : m ≤ n^2)
    (input : H.Input (hierarchyDepth n)) :
    totalTime H ≤ (n+m)*bits n^2593 := by
  have first : deadline H ≤ (n+m)*bits n^2592 := (deadline_le hn density input).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (bits_pos n) (by decide)))
  have wide : 2^1 < 2^width H := (source H).fits
  have second : Numerical.Board.playTime (source H) N M (H.autoBits+1)+1 ≤ (n+m)*bits n^2592 := by
    rw [Fintype.card_fin,Fintype.card_fin]
    exact Numerical.Board.playTime_le wide hn density (by
      have := hierarchy_autoBits_le hn input
      have := bits_two hn
      omega)
  apply (Nat.add_le_add first second).trans
  rw [← Nat.mul_two,pow_succ _ 2592,← mul_assoc]
  exact Nat.mul_le_mul_left _ (bits_two hn)

def Solves (H : Net) :=
  let prog := (algorithm H).program 8
  let x := (0,start25 G.network.rawCells)
  let time := totalTime H
  let z := Online.run (step (source H) prog) time x
  GenericRAM.Algebraic.InputFits (source H).width G.network.rawCells ∧
    time ≤ (n+m)*bits n^2593 ∧ Workspace (source H) prog x time (time+9) ∧
    OracleComp.QueriesSatisfy (· = 1) z ∧
    z.expectReal (fun a => a.result.elim 1 (fun y =>
      Random.miss (Answer G (width H) y))) ≤ ((n:ℝ)^3)⁻¹

theorem complete (hn : 2 ≤ n) (edges : ∀ e, G.src e ≠ G.dst e)
    (pos : ∀ e, 0 < G.weight e) (connected : ∀ S, Cut.Valid S → 0 < Cut.capacity G S)
    (density : m ≤ n^2) :
    ∃ (t : ℝ) (F : Side ℝ vs) (cert : Clipping.Certificate vs es G.src G.dst G.weight t F),
      Solves G (roundedNetwork G.src G.dst cert) := by
  let conn := (connected_iff G edges pos).mpr connected
  obtain ⟨t,F,cert,ok⟩ := build G hn edges pos conn density
  let H := roundedNetwork G.src G.dst cert
  let prog := (algorithm H).program 8
  let x := (0,start25 G.network.rawCells)
  have input : H.Input (hierarchyDepth n) := by
    simpa only [List.length_finRange] using rounded_input (graph G edges) (by simpa using hn) cert
  refine ⟨t,F,cert,ok.1,totalTime_le hn density input,workspace ..,
    allowed (step (source H) prog) (totalTime H) x,?_⟩
  have place := (Placed.top (s := source H) (algorithm H) 8 (algorithm_fit H)).left
  have bound := place.extend (x := x) 8 (Output G cert edges hn conn)
    (v := failureScore (Answer G (width H))) rfl (by positivity : 0 ≤ 3*((n:ℝ)^5)⁻¹)
    (fun y good _ => finish_game G cert edges hn conn good)
    (deadline H) (totalTime H) le_rfl le_rfl
  rw [failureScore_cost,failureScore_cost] at bound
  exact bound.trans ((add_le_add ok.2.2.2.2 le_rfl).trans (setup_risk hn H))

end UniformCut.RAM.Hierarchy
