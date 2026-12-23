import Algorithms.Laplacian.Variants.Grid.Online
import Algorithms.Machine.Algebraic.CopyAt

/-! A single ticket table can supply several checked solves. Restore
the private copy before each solve and keep the original intact. -/
noncomputable section
namespace GraphAlgorithms.Elim.Incidence.Machine.Stream
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Registers RAMLib.Online.Flat
open Cslib.GenericRAM.Algebraic
variable {n m r k p h w v q l : ℕ} {G : Graph n m} {d b : Vec n}
    {a : Fin 7 ↪ Fin l} {s : Data l} {τ : ℝ} {words : Table n m r k}

def restore (a : Fin 7 ↪ Fin l) (q h n m r k : ℕ) : CPU l :=
  rename a (copyAt q (h+25+poolOffset n m r) (Discrete.count n m r k))

theorem restore_spec
    (input : Cslib.GenericRAM.OutputsSlice s.mem (h+25) (checkedJob (systemInput G d b p) τ r k).front)
    (data : ∀ i, s.mem (q+i.val) = .inl (words i).val)
    (safe : q+Discrete.count n m r k ≤ h)
    (hn : 0 < n) (hw : Wide n m r p k w) (space : h+25+2^w ≤ 2^v) :
    ∃ t, Cslib.GenericRAM.ExecWithin v (restore a q h n m r k) s t
        (7*Discrete.count n m r k+7) ∧ SuppliedAt G d b p τ h words t ∧
      (∀ j, j < h ∨ h+25+2^w ≤ j → t.mem j = s.mem j) ∧
      ∀ j, (∀ i, a i ≠ j) → t.regs j = s.regs j := by
  have fit : poolOffset n m r+Discrete.count n m r k < 2^w := buffer_fits G b p hw
  have sep : (checkedJob (systemInput G d b p) τ r k).front.length ≤ poolOffset n m r :=
    front_before_pool _ _ _ _ hn
  have high : 2^Discrete.bits n m r k < 2^w := (width_limits hw).2.2.1
  obtain ⟨u,go,out,fr⟩ := copyAt_spec (s := view a s) (p := h+25+poolOffset n m r) (q := q)
    (n := Discrete.count n m r k) (z := fun i => .inl (words i).val)
    (by omega : 1 < 2^v) (by omega) (by omega) (.inl (by omega)) data (by
      intro i
      apply decide_eq_true
      exact (words i).isLt.trans (high.trans_le (by omega)))
  refine ⟨merge a s u,(Registers.exec a go).within,⟨?_,?_⟩,fun j hj => fr j (by omega),Registers.other a s u⟩
  · exact Record.keepSlice input (fun j _ hj => fr j (by omega))
  intro i
  rw [← Nat.add_assoc]
  exact out i

end GraphAlgorithms.Elim.Incidence.Machine.Stream
