import Algorithms.Matrix.Indexed.ScatterPairs
import Algorithms.Machine.Algebraic.Order

/-! A compact flag selects either the entry of a global word array
at the current key or a sentinel. Only the listed keys are visited. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.SparseCopy
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {V : Type} {n p j w a r hi : ℕ} {s : D} {e : V ≃ Fin n}
    {xs : List V} {val : V → ℝ} {label : V → ℕ}

def maskedRead : Block :=
  .branch (.test .lt ![11,23]) (loadAt 23 21 12 4) (.op (.copy 23 22))

theorem maskedCopy_spec (zero : s.regs 11 = .inr 0)
    (ptr : s.regs 12 = .inl r) (blank : s.regs 22 = .inl hi)
    (big : hi < 2^w) (small : ∀ v, label v < 2^w)
    (low : p+n ≤ r) (cap : r+n ≤ 2^w) (data : ∀ v, s.mem (r+(e v).val) = .inl (label v))
    (base : s.regs 5 = .inl p) (one : s.regs 1 = .inl 1)
    (start : s.regs 3 = .inl j) (stop : s.regs 7 = .inl (j+xs.length))
    (fromPtr : s.regs 6 = .inl a)
    (gap : p+n ≤ j) (room : j+xs.length < 2^w)
    (sep : p+n ≤ a) (fit : a+xs.length < 2^w)
    (src : OutputsSlice s.mem j (Stable.keys e xs))
    (vals : OutputsSlice s.mem a (xs.map (fun x => .inr (val x)))) :
    ∃ t, ExecWithin w (fromValues maskedRead) s t (xs.length*11+2) ∧
      (∀ x ∈ xs, t.mem (p+(e x).val) = .inl (if 0 < val x then label x else hi)) ∧
      Frame (M := real) spare (targets e p xs) s t := by
  refine fromValuesAt_spec (b := 3) (f := fun x => .inr (val x))
    (g := fun x => .inl (if 0 < val x then label x else hi)) ?_ ?_ base one start stop fromPtr
    (.inl gap) room sep fit src vals
  · intro x _ d keep same idx bit
    have test := lt_eval w ((keep 11 (by unfold spare; decide)).trans zero) bit
    by_cases pos : 0 < val x
    · have read := exec_loadWordAt (tmp := 21) (dst := 23)
        ((keep 12 (by unfold spare; decide)).trans ptr) idx
        (by omega : r+(e x).val < 2^w) (small x) ((same _ (by omega)).trans (data x))
      exact ⟨_,⟨3,le_rfl,.branch_pos (test.trans (by simp [pos])) read⟩,by simp [pos,Data.set],
        Frame.scratch read.within _ (by decide)⟩
    rw [ite_eq_right pos]
    exact ⟨_,⟨3,le_rfl,.branch_neg (test.trans (by simp [pos]))
      (exec_copy ((keep 22 (by unfold spare; decide)).trans blank) big)⟩,
      rfl,(Frame.set ..).mono (by simp) le_rfl⟩
  intro x _
  have := small x
  split <;> exact ⟨rfl,decide_eq_true (by assumption)⟩

end MatrixAlgorithms.Indexed.SparseCopy
