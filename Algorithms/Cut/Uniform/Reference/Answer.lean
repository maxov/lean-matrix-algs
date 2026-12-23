import Algorithms.Cut.Uniform.Reference.PreparedGame
import Algorithms.Machine.Randomness.Online.Extend

/-! The return value points to a cut mask in the same vertex order
as the encoded input. Its approximation is stated on the given graph. -/
noncomputable section
namespace UniformCut.RAM.Hierarchy
open GraphAlgorithms Work Sides RAMLib RAMLib.Online RAMLib.Online.Flat Cslib
open GraphAlgorithms.Congestion.Network (signSource)
variable {n m : ℕ} (G : GraphAlgorithms.Graph n m)
local notation "vs" => List.finRange n
local notation "es" => List.finRange m
local notation "Net" => Congestion.Network (Fin n) (Fin m)
local notation "N" => Fintype.card (Fin n)
local notation "M" => Fintype.card (Fin m)
local notation "V" => Fintype.equivFin (Fin n)

def totalTime (H : Net) :=
  deadline H + (Numerical.Board.playTime (source H) N M (H.autoBits+1) + 1)

theorem algorithm_fit (H : Net) : (algorithm H).size < 2^(source H).width :=
  lt_of_le_of_lt ((le_max_right ..).trans (le_max_right ..)) (Nat.lt_log2_self.trans_le
    (Nat.pow_le_pow_right (by decide) ((le_max_right ..).trans (le_max_right ..))))

def Answer (w : ℕ) (y : Exit 25) :=
  ∃ (j : ℕ) (S : Finset (Fin n)), y.1 = .inl j ∧ j+n ≤ 2^w ∧
    (∀ i, y.2.mem (j+(Fintype.equivFin (Fin n) i).val) = .inr (Cut.indicator S i)) ∧
    Approximation G S

theorem answer {w : ℕ} {z : Exit 25}
    (out : Numerical.Board.Solution G.network.indexed w z)
    (original : ∀ S, Approximation G.network.indexed S →
      Approximation G (S.map (V).symm.toEmbedding)) :
    Answer G w z ∧ z.1 = z.2.regs 8 ∧ GenericRAM.Algebraic.real.validMove w z.1 = true := by
  obtain ⟨j,S,key,ret,fit,mask,approx⟩ := out
  rw [Fintype.card_fin] at fit
  have pos : 0 < n := by
    have small := (Nat.zero_le _).trans_lt approx.1.2
    rw [Fintype.card_fin] at small
    omega
  refine ⟨⟨j,_,key,fit,?_,original S approx⟩,ret,?_⟩
  · intro i
    rw [mask]
    simp [Cut.indicator]
  rw [key]
  exact decide_eq_true (show j < 2^w by omega)

variable {t : ℝ} {F : Side ℝ (List.finRange n)} (cert : Clipping.Certificate (List.finRange n) (List.finRange m) G.src G.dst G.weight t F)
    (edges : ∀ e, G.src e ≠ G.dst e) (hn : 2 ≤ n)
    (conn : Network.Connected (List.finRange m) G.src G.dst)

theorem playAt {p w pc clock T : ℕ} {wide : 2^1 < 2^w} {prog : Program 25}
    {y : Exit 25} {loss : ℝ} {score : Score (Exit 25)}
    (good : ResultAt G cert edges hn conn p w y loss)
    (timed : score.deadline = true) :
    let H := roundedNetwork G.src G.dst cert
    let src := signSource w wide
    let game := Numerical.Board.play N M (H.autoBits+1) p
    Placed src prog pc game →
    (∀ z, Answer G w z → z.1 = z.2.regs 8 → GenericRAM.Algebraic.real.validMove w z.1 = true →
      Bound (step src prog) score (pc+game.size,z.2) clock T 0) →
    Bound (step src prog) score (pc,y.2) clock
      (Numerical.Board.playTime src N M (H.autoBits+1)+T) (3*((n:ℝ)^5)⁻¹) := by
  intro H src game place done
  obtain ⟨ps,len,_,_,_,_,_,lay,lo,guarantee,input⟩ := good
  change ps.length = H.autoBits+1 at len
  unfold game at place done
  rw [← len] at place done
  have run := input.play (wide := wide) (score := score) (H := clock) (T := T)
    guarantee.2.1 ((congrArg (fun k => (Numerical.Board.parameter k : ℝ)) len).trans
      (Numerical.Board.parameter_eq H.autoBits)) place timed (le_refl (0:ℝ)) (by
      intro z out
      obtain ⟨ok,ret,valid⟩ := answer G out guarantee.2.2
      exact done z ok ret valid)
  rw [len,add_zero,show (N:ℝ) = (n:ℝ) by rw [Fintype.card_fin]] at run
  exact run

theorem finish_game {y : Exit 25} (good : Output G cert edges hn conn y) :
    let H := roundedNetwork G.src G.dst cert
    let prog := (algorithm H).program 8
    Bound (step (source H) prog) (failureScore (Answer G (width H))) ((code H).size,y.2)
      (totalTime H) (Numerical.Board.playTime (source H) N M (H.autoBits+1)+1) (3*((n:ℝ)^5)⁻¹) := by
  let H := roundedNetwork G.src G.dst cert
  let prog := (algorithm H).program 8
  let score := failureScore (Answer G (width H))
  have fit := algorithm_fit H
  have place := (Placed.top (s := source H) (algorithm H) 8 fit).right
  rw [zero_add] at place
  obtain ⟨loss,result,_⟩ := good
  have wide : 2^1 < 2^width H := (source H).fits
  apply playAt G cert edges hn conn (wide := wide) result rfl place
  intro z ok ret key
  have stop := (algorithm H).halt (s := source H) (x := z.2) 8 fit (by rw [← ret]; exact key)
  have last := Bound.halt (v := score) (H := totalTime H) stop (le_refl (0:ℝ))
    (by rw [← ret,Prod.mk.eta]; simp [score,failureScore,Score.timed,Random.miss,ok])
  simpa only [score,failureScore,Score.timed,Score.pay,mul_zero,add_zero] using! last

end UniformCut.RAM.Hierarchy
