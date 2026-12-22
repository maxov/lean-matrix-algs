import Algorithms.Matrix.Sparse.Diffusion.Source
import Algorithms.Matrix.Indexed.GatherZip

/-! Normalize the original and reversed entries by their row masses.
Checked division maps a zero mass to zero. -/
noncomputable section
namespace MatrixAlgorithms.COO.Diffusion
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
variable {w n z q a p b : ℕ} {s t : D} {A : COO n n z} {d : Vec n}
local notation "Inv" => Source w q a A d
local notation "emit" => Record.Writer w (4 : Reg) (q+n) a Inv

def fieldCells (x : Vec n) : Cells := List.ofFn fun i => .inr (x i)

theorem fields {x : Vec n} (h : Holds s p x) : OutputsSlice s.mem p (fieldCells x) := by
  intro i hi
  simpa [fieldCells] using h ⟨i,by simpa [fieldCells] using hi⟩

def normalized (d : Vec n) (f : Fin z → Fin n) (v : Vec z) : Vec z :=
  fun i => v i / d (f i)

def divideBy (r : Reg) : Block := advance <|
  .seq (.seq (.op (.copy 7 r)) <| .seq (.op (.copy 2 12)) <| .seq (.op (.copy 5 18)) <|
    (.op (.copy 6 17))) (gatherZip Scalar.div)

theorem divideBy_spec {r : Reg} {f : Fin z → Fin n} {u : ℕ}
    (read : ∀ s, Inv s → s.regs r = .inl u ∧ Indices s u f ∧ a ≤ u ∧ u+z < 2^w) :
    emit (divideBy r) (fieldCells (normalized d f A.value)) (z*22+11+1) := by
  apply advance_spec (k := z) (by simp [fieldCells]) (by rfl)
  intro p s h ptr lo hi
  obtain ⟨base,data,high,fit⟩ := read s h
  have hv := h.bounds.2.2.2
  let v := (((s.set 7 (.inl u)).set 2 (.inl z)).set 5 (.inl q)).set 6 (.inl (a+weights z))
  have setup : Exec w (.seq (.op (.copy 7 r)) <| .seq (.op (.copy 2 12)) <|
      .seq (.op (.copy 5 18)) (.op (.copy 6 17))) s v 4 :=
    thenDo 3 (exec_copy base (by omega)) <|
    thenDo 2 (exec_copy (n := z) (by exact h.count) (by omega)) <|
    thenDo 1 (exec_copy (n := q) (by exact h.mass) (by omega))
      (exec_copy (n := a+weights z) (by exact h.val) (by omega))
  obtain ⟨t,go,out,keep,fr⟩ := gatherZip_spec (s := v) (w := w) (q := q) (v := a+weights z)
    (r := u) Scalar.div ⟨h.one,rfl⟩ ptr rfl rfl rfl (by omega) (by omega) fit.le hv.le
    (.inl lo) (by omega) (by omega) h.mat.weight h.vec data
  refine ⟨t,?_,(keep 4 (by decide) (by decide)).trans ptr,
    keep 2 (by decide) (by decide),fields out,fr⟩
  exact (setup.within.seq go).mono (by change 4+(z*22+7) ≤ z*22+11; omega)

theorem forward_spec : emit (divideBy 15) (fieldCells (normalized d A.row A.value)) (z*22+11+1) :=
  divideBy_spec (u := a+1) fun _ h => ⟨h.row,h.mat.row,by omega,h.bounds.2.1⟩

theorem reverse_spec : emit (divideBy 16) (fieldCells (normalized d A.col A.value)) (z*22+11+1) :=
  divideBy_spec (u := a+columns z) fun _ h => ⟨h.col,h.mat.col,by omega,h.bounds.2.2.1⟩

end MatrixAlgorithms.COO.Diffusion
