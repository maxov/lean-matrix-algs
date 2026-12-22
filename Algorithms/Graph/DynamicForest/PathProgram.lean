import Algorithms.Graph.DynamicForest.PathExpose

/-! A flat, halting forest root query with in-place exposure and peak workspace. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest.Machine
open Classical RAMLib.Sequence RAMLib.Algebraic.PathNode RAMLib.Algebraic.PathLookup
open RAMLib.Algebraic.Spine RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} {a : Layout V} {s t : RAMLib.Algebraic.Spine.State} {P D : V → V → Prop}
    {w b p n : ℕ} {f : V → ℝ} {v x : V} {A : Shelf V} {r : Rope V} {up : V → Option V}

variable [Fintype V] {idx : Index V}

theorem accessPath_size : accessPath.size = 8220 := by rfl

theorem root_program (h : Rooted P) (ok : idx.Valid P D f)
    (size : Fintype.card V < 2^b) (wide : 14 ≤ w)
    (stored : Stored w b a p idx.up idx.paths s) (input : s.regs 18 = .inl (a.addr 0 x)) :
    let z := expose idx.up b (Fintype.card V) idx.paths x
    let prog := accessPath.program 16
    (∃ t y j, j ≤ cost b (1 + changes D (access P D x)) ∧
      Runs w prog ⟨0,s⟩ ⟨accessPath.size,t⟩ j ∧
      Executes w prog ⟨0,s⟩ (.inl (a.addr 0 y)) (j+1) ∧
      Above P x y ∧ IsRoot P y ∧ AtTop w b a p idx.up z.store t z.path y ∧
      (Index.mk idx.up z.store).Valid P (access P D x) f ∧
      ∀ j ≥ p+4*b, t.mem j = s.mem j) ∧
    ∀ fuel, RAMLib.Clock.Space w prog fuel ⟨0,s⟩ (workspace b p) := by
  obtain ⟨t,y,e,out,above,root,valid,frame⟩ := accessPath_spec h ok size stored input
  have pc (i) (le : i ≤ accessPath.size) : real.validPC w i = true := by
    apply decide_eq_true
    rw [accessPath_size] at le
    exact lt_of_lt_of_le (by omega : i < 2^14) (Nat.pow_le_pow_right (by decide) wide)
  have fit : real.validMove w (t.regs 16) = true := by
    rw [out.key]
    have bd : a.addr 0 y < 2^w := stored.space.bound (some y)
    simp [admissible,bd]
  obtain ⟨⟨j,le,run,halt⟩,space⟩ := e.finish 16 pc fit
  rw [out.key] at halt
  have ub := (expose_spec h ok.pref ok.paths size ok.parent x).work
  exact ⟨⟨t,y,j,le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ub) _),
    run,halt,above,root,out,valid,frame⟩,space⟩

end GraphAlgorithms.DynamicForest.Machine
