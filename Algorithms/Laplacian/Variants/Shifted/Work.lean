import Algorithms.Laplacian.Variants.Shifted.Cost
import Algorithms.Machine.Algebraic.Search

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

open Refinement (answer verdict checkedEnc)

theorem solve_work {valid : Request → Prop} {R : Request → List ℝ → Prop}
    (spec : ∀ b, valid b → ∀ F, Represents b.trace F →
      R b (List.ofFn (answer b.toProblem F))) :
    UniformSearchComputableInOLogWord enc vectorEnc valid R solveSize workBound := by
  apply search_work (p := solve) (ret := 17) (T := solveCharge)
    (k := 12) (c := 1000) (by decide) (by decide) (by decide)
  · intro b hb
    obtain ⟨wide,fit,bits⟩ := fits_width b le_rfl
    obtain ⟨t,F,run,ok,out,_⟩ := solve_spec b.pos b.positive
      (unpack b rfl (initial_slice _) wide fit) bits
    exact ⟨_,_,spec b hb F ok,run,out⟩
  intro b _
  exact (Nat.add_le_add_right (Nat.le_add_right _ _) 1).trans (check_bound b)

theorem checked_work {valid : Request × ℝ → Prop} {R : Request × ℝ → List ℝ × Bool → Prop}
    (spec : ∀ b τ, valid (b,τ) → ∀ F, Represents b.trace F →
      let y := answer b.toProblem F
      R (b,τ) (List.ofFn y,verdict b.toProblem y τ)) :
    UniformSearchComputableInOLogWord targetEnc checkedEnc valid R
      (fun bt => solveSize bt.1) workBound := by
  apply search_work (p := checked) (ret := 17) (T := checkCharge)
    (k := 12) (c := 1000) (by decide) (by decide) (by decide)
  · rintro ⟨b,τ⟩ hb
    obtain ⟨wide,fit,bits⟩ := fits_width b le_rfl
    obtain ⟨src,cell⟩ := unpackTarget b τ rfl (initial_slice _) wide fit
    obtain ⟨t,F,run,ok,out,_⟩ := checked_spec b.pos b.positive src bits cell
    exact ⟨_,_,spec b τ hb F ok,run,out⟩
  exact fun bt _ => check_bound bt.1

theorem solve_execute (b : Request) (hw : Cslib.WordRAM.logWidth 12 (solveSize b) ≤ w) :
    ∃ F : Raw b.n b.n, ∃ j, Represents b.trace F ∧
      ExecutesSlice (M := real) w (solve.program 17) (.initList (.inl 0) (enc.encode b))
        (vectorEnc.encode (List.ofFn (answer b.toProblem F))) j ∧ j ≤ solveCharge b+1 := by
  obtain ⟨wide,fit,bits⟩ := fits_width b hw
  obtain ⟨t,F,⟨j,le,run⟩,ok,out,_⟩ := solve_spec b.pos b.positive
    (unpack b rfl (initial_slice _) wide fit) bits
  have pc : solve.size < 2^12 := by decide
  exact ⟨F,j+1,ok,out.halt run (pc.trans_le (Nat.pow_le_pow_right (by decide)
    ((Nat.le_mul_of_pos_right 12 (Nat.succ_pos _)).trans hw))),Nat.add_le_add_right le 1⟩

theorem checked_execute (b : Request) (τ : ℝ)
    (hw : Cslib.WordRAM.logWidth 12 (solveSize b) ≤ w) :
    ∃ F : Raw b.n b.n, ∃ j, Represents b.trace F ∧
      (let y := answer b.toProblem F
       ExecutesSlice (M := real) w (checked.program 17)
         (.initList (.inl 0) (targetEnc.encode (b,τ)))
         (checkedEnc.encode (List.ofFn y,verdict b.toProblem y τ)) j) ∧
      j ≤ checkCharge (b,τ)+1 := by
  obtain ⟨wide,fit,bits⟩ := fits_width b hw
  obtain ⟨src,cell⟩ := unpackTarget b τ rfl (initial_slice _) wide fit
  obtain ⟨t,F,⟨j,le,run⟩,ok,out,_⟩ := checked_spec b.pos b.positive src bits cell
  have pc : checked.size < 2^12 := by decide
  exact ⟨F,j+1,ok,out.halt run (pc.trans_le (Nat.pow_le_pow_right (by decide)
    ((Nat.le_mul_of_pos_right 12 (Nat.succ_pos _)).trans hw))),Nat.add_le_add_right le 1⟩

end
end GraphAlgorithms.Elim.Incidence.Machine
