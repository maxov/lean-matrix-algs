import Applications.Cut.Nonuniform.Trial.Emit

/-! A complete score row. The enclosing trial loop can keep the raw
factor, radii, input bits and completed rows above the two grid rows. -/
namespace SC.TrialRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q)
open MatrixAlgorithms.Dense (flat)

variable {n w p q r i j t : ℕ} {s a b : X} {d : Fin n → Fin n → ℚ}
    {v : Fin n → ℚ} {σ : Index d → Bool} {x : Fin n} {u : Index d} {z : ℚ}

def row : Prog :=
  .seq (.op (.const 35 (.word 0))) (.loop (belowLength 35 30) emit)

def rowCost (d : Fin n → Fin n → ℚ) := 1+(n*(scalarCost d+3+2)+2)

theorem row_spec (h : Inputs s w r q p d v σ) (sep : Apart d r q p) :
    ∃ a, ExecWithin w row s a (rowCost d) ∧ Stable s a 35 ∧
      ArrayAt (view a) w p (score d v σ) ∧
      ∀ j, (j < MeshRAM.keys n ∨ low n ≤ j) → (j < p ∨ p+n ≤ j) → a.mem j = s.mem j := by
  let b := s.set 35 (.inl 0)
  have k : Stable s b 35 := fun j _ hj => Function.update_of_ne (ne_of_lt hj) _ _
  have start : Rows s w r q p d v σ 0 b :=
    ⟨k,h.keep k (fun _ _ => rfl),rfl,fun _ hi => False.elim (by omega),fun _ _ _ => rfl⟩
  have fit := h.room
  obtain ⟨a,run,g⟩ := scan 35 30 (show n < 2^w by omega)
    (Rows s w r q p d v σ) (fun _ _ h => ⟨h.row,h.args.len⟩) start
    (fun _ _ h hi => emit_spec sep h hi)
  exact ⟨_,(exec_word (Nat.two_pow_pos w)).within.seq run,g.keep,⟨fit,fun x => g.done x x.isLt⟩,
    g.rest⟩

theorem time (d : Fin n → Fin n → ℚ) :
    rowCost d = 3+n*(9+(rationalScales d).card*(peak d+4)) := by
  unfold rowCost scalarCost
  ring

theorem tape_row {G : Fin n → Fin n → ℚ} (bits : Fin (tapeLength G) → Bool)
    (h : Inputs s w r q p (distances (factor G).2)
      (fun x => rationalProj ((factor G).2 x) (first G bits)) (second G bits))
    (sep : Apart (distances (factor G).2) r q p) :
    ∃ a, ExecWithin w row s a (rowCost (distances (factor G).2)) ∧ Stable s a 35 ∧
      ArrayAt (view a) w p (fastSampler (factor G).2 (unpack G bits)) ∧
      ∀ j, (j < MeshRAM.keys n ∨ low n ≤ j) → (j < p ∨ p+n ≤ j) → a.mem j = s.mem j := by
  rw [← from_tape]
  exact row_spec h sep

end SC.TrialRAM
