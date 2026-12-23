import Algorithms.Cut.Uniform.Reference.PreparedGame
import Algorithms.Machine.Randomness.Online.Extend

/-! Run from the original cells through the first full numerical turn
on one clock. The same physical board witnesses the setup and the rate
iteration, solver supply and probe batch, including the ordering of both vertex and edge arrays. -/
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

def firstTurnTime (H : Net) :=
  deadline H + (Numerical.Board.turnTime (source H) N M (H.autoBits+1) + 1)

theorem combined_fit (H : Net) : (withTurn H).size < 2^(source H).width :=
  lt_of_le_of_lt ((le_max_left ..).trans (le_max_right ..)) (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide)
    ((le_max_right ..).trans (le_max_right ..))))

variable {t : ℝ} {F : Side ℝ (List.finRange n)} (cert : Clipping.Certificate (List.finRange n) (List.finRange m) G.src G.dst G.weight t F)
    (edges : ∀ e, G.src e ≠ G.dst e) (hn : 2 ≤ n)
    (conn : Network.Connected (List.finRange m) G.src G.dst)

def TurnComplete (z : Exit 25) := Output G cert edges hn conn z (@Numerical.Board.Completed)

theorem finish_turn {y : Exit 25}
    (good : Output G cert edges hn conn y)
    (valid : GenericRAM.Algebraic.real.validMove (width (roundedNetwork G.src G.dst cert)) y.1 = true) :
    let H := roundedNetwork G.src G.dst cert
    let prog := (withTurn H).program 8
    Bound (step (source H) prog) (failureScore (TurnComplete G cert edges hn conn)) ((code H).size,y.2)
      (firstTurnTime H) (Numerical.Board.turnTime (source H) N M (H.autoBits+1)+1) (Numerical.Board.turnRisk n) := by
  let H := roundedNetwork G.src G.dst cert
  let prog := (withTurn H).program 8
  let score := failureScore (TurnComplete G cert edges hn conn)
  have fit := combined_fit H
  have place := (Placed.top (s := source H) (withTurn H) 8 fit).right
  rw [zero_add] at place
  obtain ⟨loss,⟨ps,len,approx,budget,cap,sol,probe,lay,lo,guarantee,input⟩,risk⟩ := good
  change ps.length = H.autoBits+1 at len
  change Placed _ prog _ (Numerical.Board.turn N M (H.autoBits+1) (base H)) at place
  rw [← len] at place
  dsimp only
  have wide : 2^1 < 2^width H := (source H).fits
  have run := input.pending.turn (wide := wide) (score := score)
    (H := firstTurnTime H) (T := 1) (
      (congrArg (fun k => (Numerical.Board.parameter k : ℝ)) len).trans
        (Numerical.Board.parameter_eq H.autoBits)) place rfl (le_refl (0:ℝ)) (by
      intro z rated key
      have ret := rated.choose_spec.2.2.1
      have ok : TurnComplete G cert edges hn conn (z.2.regs 8,z.2) := by
        rw [← ret,Prod.mk.eta]
        exact ⟨loss,⟨ps,len,approx,budget,cap,sol,probe,lay,lo,guarantee,⟨input.ne,rated⟩⟩,risk⟩
      have stop := (withTurn H).halt (s := source H) (x := z.2) 8 fit
        (by rw [← ret,key]; exact valid)
      have last := Bound.halt (v := score) (H := firstTurnTime H) stop (le_refl (0:ℝ))
        (by simp [score,failureScore,Score.timed,Random.miss,ok])
      rw [len]
      simpa only [score,failureScore,Score.timed,Score.pay,mul_zero,add_zero] using! last)
  rw [len,add_zero, show Numerical.Board.turnRisk N = Numerical.Board.turnRisk n by rw [Fintype.card_fin]] at run
  exact run

set_option exponentiation.threshold 1024 in
theorem firstTurnTime_le {H : Net} (hn : 2 ≤ n) (density : m ≤ n^2)
    (input : H.Input (hierarchyDepth n)) :
    firstTurnTime H ≤ (n+m)*bits n^821 := by
  have first := deadline_le hn density input
  have wide : 2^1 < 2^width H := (source H).fits
  have second : Numerical.Board.turnTime (source H) N M (H.autoBits+1) ≤ (n+m)*bits n^127 := by
    rw [Fintype.card_fin,Fintype.card_fin]
    exact Numerical.Board.turnTime_le wide hn density (by
      have := hierarchy_autoBits_le hn input
      have := bits_two hn
      omega)
  have lo := bits_two hn
  have pos := bits_pos n
  let A := (n+m)*bits n^onlineExponent
  have more : Numerical.Board.turnTime (source H) N M (H.autoBits+1) + 1 ≤ A := by
    have small : 0 < (n+m)*bits n^127 := by positivity
    calc
      _ ≤ (n+m)*bits n^127 * bits n := by
        have := Nat.mul_le_mul_left ((n+m)*bits n^127) lo
        omega
      _ ≤ A := by
        rw [mul_assoc,← pow_succ]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by decide))
  apply (Nat.add_le_add first more).trans
  change A+A ≤ _
  rw [← Nat.mul_two]
  exact (Nat.mul_le_mul_left A lo).trans_eq (by unfold A; rw [mul_assoc,← pow_succ]; rfl)

/-- One finite fair-bit program from the original weighted graph to the
first turn’s updated cut and weights. Faults and timeouts count as failures. -/
theorem firstTurn (hn : 2 ≤ n) (edges : ∀ e, G.src e ≠ G.dst e)
    (pos : ∀ e, 0 < G.weight e) (connected : ∀ S, Cut.Valid S → 0 < Cut.capacity G S)
    (density : m ≤ n^2) :
    ∃ (t : ℝ) (F : Side ℝ vs) (cert : Clipping.Certificate vs es G.src G.dst G.weight t F),
      let H := roundedNetwork G.src G.dst cert
      let conn := (connected_iff G edges pos).mpr connected
      let prog := (withTurn H).program 8
      let x := (0,start25 G.network.rawCells)
      let time := firstTurnTime H
      let z := Online.run (step (source H) prog) time x
      GenericRAM.Algebraic.InputFits (source H).width G.network.rawCells ∧
      time ≤ (n+m)*bits n^821 ∧ Workspace (source H) prog x time (time+9) ∧
      OracleComp.QueriesSatisfy (· = 1) z ∧
      z.expectReal (fun a => a.result.elim 1 (fun y =>
        Random.miss (TurnComplete G cert edges hn conn y))) ≤ ((n:ℝ)^3)⁻¹ := by
  let conn := (connected_iff G edges pos).mpr connected
  obtain ⟨t,F,cert,ok⟩ := build G hn edges pos conn density
  let H := roundedNetwork G.src G.dst cert
  let prog := (withTurn H).program 8
  let x := (0,start25 G.network.rawCells)
  have input : H.Input (hierarchyDepth n) := by
    simpa only [List.length_finRange] using rounded_input (graph G edges) (by simpa using hn) cert
  refine ⟨t,F,cert,ok.1,firstTurnTime_le hn density input,workspace ..,allowed (step (source H) prog) (firstTurnTime H) x,?_⟩
  have place := (Placed.top (s := source H) (withTurn H) 8 (combined_fit H)).left
  have bound := place.extend (x := x) 8 (Output G cert edges hn conn)
    (v := failureScore (TurnComplete G cert edges hn conn)) rfl (by unfold Numerical.Board.turnRisk Work.share; positivity : 0 ≤ Numerical.Board.turnRisk n)
    (fun _ => finish_turn G cert edges hn conn) (deadline H) (firstTurnTime H) le_rfl le_rfl
  rw [failureScore_cost,failureScore_cost] at bound
  apply bound.trans
  exact (add_le_add ok.2.2.2.2 (Numerical.Board.turnRisk_le hn)).trans (setup_risk hn H)

end UniformCut.RAM.Hierarchy
