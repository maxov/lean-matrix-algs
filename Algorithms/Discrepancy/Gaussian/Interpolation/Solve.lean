import Algorithms.Discrepancy.Gaussian.Interpolation.Transfer

import Algorithms.Matrix.Rational.Pair
import Algorithms.Machine.RAM.Registers

/-! Call the two-right-hand-side solver on the memory just prepared.
The returned vectors agree entrywise with coeffRun. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Interpolation
open Sampling
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k : ℕ} {s a t : X} {A : Table n} {x : ℚ} {c : Fin (n+1)}

open MatrixAlgorithms.Elimination

def bank : Fin 24 ↪ Fin 48 := Fin.castLEEmb (by decide)
def solve : Prog := Registers.rename bank (Rational.block pairProgram)

theorem solution_eq (A : Table n) :
    solutions (problem A) = parts (coeffRun A) := by
  simp [problem,solutions,solution,parts,coeffRun,read_store,gaussJordan_eq,
    -List.ofFn_succ]

def limit (n : ℕ) := pairBase (n+1) + MatrixAlgorithms.Elimination.scratch (n+1) + 2 + (n+1)

theorem solve_spec (h : Header s n) (zero : s.regs 0 = .inl 0)
    (data : OutputsSlice s.mem 0 ((twoEnc ℚ).encode (problem A))) (fit : limit n < 2^w) :
    ∃ t, Exec w solve s t (pairTime (n+1)) ∧ Header t n ∧ slice 23 enc w (parts (coeffRun A)) t := by
  obtain ⟨a,run,out,_⟩ := MatrixAlgorithms.Rational.pair_call (s := Registers.view bank s)
    (problem A) zero data fit
  rw [solution_eq] at out
  obtain ⟨p,ptr,ok,len,cells,valid⟩ := out
  have high : High s (Registers.merge bank s a) := by
    intro i hi
    apply Registers.other
    intro j eq
    have : j.val = i.val := congrArg Fin.val eq
    omega
  exact ⟨_,Registers.exec bank run,h.keep high,p,(Registers.read bank s a 23).trans ptr,
    ok,len,cells,valid⟩

def program : Prog := .seq Sampling.program (.seq relocate (.seq grid solve))
def budget (n : ℕ) :=
  Sampling.budget n+(transferCost n+(gridCost n+pairTime (n+1)))

theorem program_spec (zero : s.regs 0 = .inl 0) (cells : OutputsSlice s.mem 0 (input.encode ⟨n,A⟩))
    (fit : endPtr n < 2^w) (room : limit n < 2^w) :
    ∃ t, ExecWithin w program s t (budget n) ∧ Header t n ∧
      slice 23 enc w (parts (coeffRun A)) t := by
  obtain ⟨a,gen,h,samplesOut⟩ := Sampling.program_spec (A := A) zero cells fit
  obtain ⟨b,copy,g,vals⟩ := relocate_spec (A := A) h fit samplesOut
  have gridFit : gridEnd n < 2^w := by
    unfold endPtr dstIm dstRe srcIm Sampling.start imagBase secondHead realBase Sampling.first at fit
    omega
  obtain ⟨u,write,init,mat,gu,rest⟩ := grid_spec gridFit g
  have kept : OutputsSlice u.mem (gridEnd n) (enc.encode (parts (samples A))) :=
    fun i hi => (rest _ (Nat.le_add_right ..)).trans (vals i hi)
  obtain ⟨t,run,k,out⟩ := solve_spec (A := A) gu init (solver_cells (A := A) mat kept) room
  exact ⟨_,gen.seq (copy.seq (write.seq run)).within,k,out⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Interpolation
