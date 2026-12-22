import Algorithms.Matrix.Indexed.ScatterPairs

/-! Convert compact field flags to word labels at their global keys.
A positive flag and a nonpositive flag have independent caller-supplied
labels. The initial contents at the keys are irrelevant. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.SparseCopy
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {V : Type} {n p j w a lo hi : ℕ} {s t : D} {e : V ≃ Fin n}
    {xs : List V} {val : V → ℝ}

def labelFlag : Block :=
  .branch (.test .lt ![11,23]) (.op (.copy 23 22)) (.op (.copy 23 0))

theorem labelFlag_spec {x : ℝ} (zero : s.regs 11 = .inr 0)
    (off : s.regs 0 = .inl lo) (onBit : s.regs 22 = .inl hi)
    (small : lo < 2^w) (big : hi < 2^w) (bit : s.regs 23 = .inr x) :
    ∃ t, ExecWithin w labelFlag s t 3 ∧ t.regs 23 = .inl (if 0 < x then hi else lo) ∧
      Frame (M := real) {21,23} ∅ s t := by
  have test := lt_eval w zero bit
  by_cases pos : 0 < x
  · rw [ite_eq_left pos]
    exact ⟨_,⟨2,by decide,.branch_pos (test.trans (by simp [pos])) (exec_copy onBit big)⟩,
      rfl,(Frame.set ..).mono (by simp) le_rfl⟩
  rw [ite_eq_right pos]
  exact ⟨_,⟨3,le_rfl,.branch_neg (test.trans (by simp [pos])) (exec_copy off small)⟩,
    rfl,(Frame.set ..).mono (by simp) le_rfl⟩

theorem labels_spec (zero : s.regs 11 = .inr 0)
    (off : s.regs 0 = .inl lo) (onBit : s.regs 22 = .inl hi)
    (small : lo < 2^w) (big : hi < 2^w)
    (base : s.regs 5 = .inl p) (one : s.regs 1 = .inl 1)
    (start : s.regs 3 = .inl j) (stop : s.regs 7 = .inl (j+xs.length))
    (fromPtr : s.regs 6 = .inl a)
    (gap : p+n ≤ j) (room : j+xs.length < 2^w)
    (sep : p+n ≤ a) (fit : a+xs.length < 2^w)
    (src : OutputsSlice s.mem j (Stable.keys e xs))
    (vals : OutputsSlice s.mem a (xs.map (fun x => .inr (val x)))) :
    ∃ t, ExecWithin w (fromValues labelFlag) s t (xs.length*11+2) ∧
      (∀ x ∈ xs, t.mem (p+(e x).val) = .inl (if 0 < val x then hi else lo)) ∧
      Frame (M := real) spare (targets e p xs) s t := by
  refine fromValues_spec (b := 3) (f := fun x => .inr (val x))
    (g := fun x => .inl (if 0 < val x then hi else lo)) ?_ ?_ base one start stop fromPtr
    (.inl gap) room sep fit src vals
  · intro x _ d keep bit
    exact labelFlag_spec ((keep 11 (by unfold spare; decide)).trans zero)
      ((keep 0 (by unfold spare; decide)).trans off)
      ((keep 22 (by unfold spare; decide)).trans onBit) small big bit
  intro x _
  split <;> exact ⟨rfl,decide_eq_true (by assumption)⟩

end MatrixAlgorithms.Indexed.SparseCopy
