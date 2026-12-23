import Computation.Record.Fold
import Algorithms.Matrix.Workspace.Copy
import Algorithms.Matrix.Workspace.Fit
import Algorithms.Matrix.Workspace.Sparse
import Algorithms.Matrix.Workspace.Output

/-! Copy a resident sparse table from any accessible address. The
copied table retains the original ordering, including repeated entries. -/
noncomputable section
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
variable {a m n z w b : ℕ} {s t : Machine} {i j : Page} {p q : Slot}

theorem copyPacked_spec {xs : Cells} (h : Ready w a s) (len : get s p = .inl xs.length)
    (src : get s q = .inl b) (data : OutputsSlice s.mem b xs) (valid : Record.Valid w xs)
    (size : xs.length < a) (room : b+xs.length ≤ 2^w)
    (safe : b+xs.length ≤ base a j ∨ base a j ≤ b) :
    ∃ t, ExecWithin w (copyFrom p q j) s t (4+(1+(xs.length*7+2))) ∧
      Packed a t j xs ∧ Changed a s t j := by
  let P (mem : ℕ → Cell) := OutputsSlice mem (base a j) xs
  suffices ∃ t, ExecWithin w (copyFrom p q j) s t (4+(1+(xs.length*7+2))) ∧
      P t.mem ∧ Changed a s t j by
    obtain ⟨t,run,out,fr⟩ := this
    exact ⟨_,run,⟨size,out⟩,fr⟩
  unfold copyFrom
  apply page_spec P h (by simp only [List.map_cons,List.map_nil]; decide)
  intro d mem setup
  simp only [List.map_cons,List.map_nil,List.cons.injEq,h.one,h.ptr,src,len] at setup
  obtain ⟨one,num,dest,atSrc,_⟩ := setup
  have := h.room j
  obtain ⟨t,run,out,_,rest⟩ := Kernel.copySlice (l := xs)
    ⟨one,num⟩ dest atSrc (by decide) (by omega : xs.length < 2^w)
    (by omega) room safe rfl (by rw [mem]; exact data) valid
  exact ⟨_,run.within,out,fun k hk => rest k (by omega)⟩

theorem copySparse_spec {A : COO m n z} {d : Machine} {stride : ℕ} (h : Ready w a s)
    (len : get s p = .inl (COO.height z)) (src : get s q = .inl (base stride i))
    (data : SparsePage stride d i A) (mem : ∀ k, base stride i ≤ k → s.mem k = d.mem k)
    (rows : m < a) (cols : n < a) (size : COO.height z < a)
    (room : base stride i+stride < 2^w) (safe : base a j ≤ base stride i) :
    ∃ t, ExecWithin w (copyFrom p q j) s t (4+(1+(COO.height z*7+2))) ∧
      SparsePage a t j A ∧ Changed a s t j := by
  obtain ⟨B,eq,cells⟩ := data
  have := h.room j
  have zz : z < a := by unfold COO.height at size; omega
  have small := cells.size
  rw [COO.triples_length] at small
  obtain ⟨t,run,out,keep⟩ := copyPacked_spec h (by rw [COO.triples_length]; exact len) src
    (Record.keepSlice cells.data fun k hk _ => mem k hk) (triples_valid B (by omega) (by omega) (by omega))
    (by rwa [COO.triples_length]) (by rw [COO.triples_length]; omega) (.inr safe)
  rw [COO.triples_length] at run
  exact ⟨_,run,⟨_,eq,out⟩,keep⟩

end MatrixAlgorithms.Workspace
