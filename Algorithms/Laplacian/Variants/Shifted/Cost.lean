import Algorithms.Laplacian.Variants.Shifted.Run

namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

open Refinement (Problem cache number)
variable {w n m M r : ℕ} {s t : D} {a : Problem}
  {supply : Supply (a.n+1) ((a.m+a.n)*r)}

open MatrixAlgorithms.SparseFactor
open Refinement (resultPtr thresholdAt packed)
variable {τ : ℝ}

def scale (n m r p : ℕ) := (p+1)*volume n m r
def solveSize (b : Request) := scale b.n b.m b.r b.bits

def fits (b : Request) (w : ℕ) := b.r < 2^w ∧
  (arena b.toProblem b.r).high < 2^w ∧ 4*b.bits < 2^w

theorem fits_scale (b : Problem) (r : ℕ) (hw : Cslib.WordRAM.logWidth 12 (scale b.n b.m r b.bits) ≤ w) :
    r < 2^w ∧ (arena b r).high < 2^w ∧ 4*b.bits < 2^w := by
  have h : Cslib.WordRAM.logWidth 8 (scale b.n b.m r b.bits) ≤ w :=
    (Nat.mul_le_mul_right _ (by decide : 8 ≤ 12)).trans hw
  have le : volume b.n b.m r ≤ scale b.n b.m r b.bits := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have low : Cslib.WordRAM.logWidth 8 (volume b.n b.m r) ≤ w := by
    refine le_trans ?_ h
    exact Nat.mul_le_mul_left _ (Nat.succ_le_succ
      (Nat.log_mono_right le))
  obtain ⟨wide,room⟩ := width b r low
  have space := (space_of_width h).2
  have bits : b.bits+1 ≤ scale b.n b.m r b.bits := Nat.le_mul_of_pos_right _ (by unfold volume; omega)
  exact ⟨wide,room,by omega⟩

theorem fits_width (b : Request) (hw : Cslib.WordRAM.logWidth 12 (solveSize b) ≤ w) :
    fits b w :=
  fits_scale b.toProblem b.r hw

def solveCharge (b : Request) := charge b.n b.m b.r b.bits b.trace
def checkCharge (bt : Request × ℝ) := solveCharge bt.1 + overhead bt.1.n bt.1.m

theorem check_bound (b : Request) :
    solveCharge b + overhead b.n b.m + 1 ≤ 1000*workBound (solveSize b) := by
  have path := outcome_path b.G b.x b.pos b.positive b.supply
  have cap := draws_le path
    (split_size (Schur.grounded b.G b.x (fun i => (b.pos i).le)) b.r b.positive)
  simp only [Elim.setup,initial,zero_add,active_card] at cap
  have len : b.trace.draws ≤ b.n*((b.m+b.n)*b.r) := cap
  have v : b.n+b.m+b.trace.draws+1 ≤ volume b.n b.m b.r := by
    unfold volume
    rw [Nat.succ_mul]
    omega
  have le : volume b.n b.m b.r ≤ solveSize b := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have small : solveSize b ≤ workBound (solveSize b) :=
    Nat.le_mul_of_pos_right _ (Nat.add_pos_left (by decide) _)
  have a : budget b.n b.m b.r b.trace+1 ≤ 600*workBound (solveSize b) :=
    (worst path).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul le
      (Nat.add_le_add_left (Nat.clog_monotone 2 le) _)))
  have cost : Refinement.cost b.n b.m b.trace.draws b.bits+1 ≤ 308*solveSize b :=
    (Refinement.cost_le ..).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ v))
  unfold solveCharge charge overhead Refinement.checkTime
  omega

end
end GraphAlgorithms.Elim.Incidence.Machine
