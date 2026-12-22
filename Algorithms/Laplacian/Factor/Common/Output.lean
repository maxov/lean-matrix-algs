import Algorithms.Laplacian.Execution.Input
import Algorithms.Laplacian.Variants.Tickets.Laplacian.Cholesky

/-! Machine entry, output encoding and the base plan for sampled factors. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online MatrixAlgorithms.SparseFactor
open Laplacian (problem prepTime)
noncomputable section
variable {n m r k p pc H B u c : ℕ} {G : Graph n m} {b : Vec n}
    {src : Online.Source} {s : D} {η δ : ℝ} {program : Flat.Program 24} {score : Score (Flat.Exit 24)}

def factorPlan (s : Online.Source) (n m r : ℕ) : Plan :=
  ⟨prepTime n+62+fixed s n m r+1,228+2*Tally.unitTime s⟩

def Returns (w : ℕ) (out : Flat.Exit 24) (cells : Cells) :=
  ∃ ptr, out.1 = .inl ptr ∧ ptr < 2^w ∧ ptr+cells.length ≤ 2^w ∧
    OutputsSlice out.2.mem ptr cells ∧ ∀ v ∈ cells, admissible w v = true

theorem returned {β : Type} {enc : ValueEncoding real β} {val : β} {reg : Reg}
    (out : slice reg enc src.width val s) :
    real.validMove src.width (s.regs reg) = true ∧
      Returns src.width (s.regs reg,s) (enc.encode val) := by
  obtain ⟨p,h,fit,room,mem,valid⟩ := out
  exact ⟨by rw [h]; exact decide_eq_true fit, p,h,fit,room,mem,valid⟩

def FactorRep (w : ℕ) (z : Discrete.Result (n+1)) (out : Flat.Exit 24) :=
  ∃ F : Raw n n, Represents z.1 F ∧ (∃ L, Laplacian.Encodes F L ∧ Schur.nnz L ≤ n+z.1.draws) ∧
    Returns w out (resultEnc.encode ⟨n,F⟩)

def machine (src : Online.Source) (code : Flat.Block 24) (reg : Reg) :=
  Flat.step src (code.program reg)

def entry (G : Graph n m) (b : Vec n) (p r : ℕ) (src : Online.Source) : Flat.State 24 :=
  (0,MatrixAlgorithms.initial (input G b p r (2^src.bits)))

abbrev Execution (G : Graph n m) (hr : 0 < r) (s : Online.Source) (k : ℕ) (δ : ℝ)
    (plan : Plan) (code : Flat.Block 24) (out : Reg) (x : Flat.State 24)
    (rep : Discrete.Result (n+1) → Flat.Exit 24 → Prop) :=
  Contract (machine s code out) x (joint G hr) rep (plan.meanTime n m r)
    (2*Plan.samples n m r) (plan.deadline n m r k) (Plan.loss n m r k δ)

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact
