import Algorithms.Matrix.Vector.Normalize
import Algorithms.Matrix.Workspace.Memory

/-! In-place normalization of a resident page, including zero sums. -/
noncomputable section
namespace MatrixAlgorithms.Workspace
open Cslib.GenericRAM RAMLib RAMLib.Registers

def normalize (p : Slot) (i : Page) : Program :=
  invokeWith [(1,33),(2,p),(4,slot i)] Vector.normalizeAt

theorem normalize_spec {n a w : ℕ} {s : Machine} {p : Slot} {i : Page} {x : Vec n}
    (h : Ready w a s) (len : get s p = .inl n) (input : Stored a s i x) :
    ∃ t, ExecWithin w (normalize p i) s t (14*n+15) ∧
      Stored a t i (Vector.normalized x) ∧ Changed a s t i := by
  rw [show 14*n+15 = 3+(14*n+12) by omega]
  apply write_spec h (by simp only [List.map_cons,List.map_nil]; decide) input.size
  intro d mem setup
  simp only [List.map_cons,List.map_nil,List.cons.injEq,h.one,h.ptr,len] at setup
  obtain ⟨one,size,base,_⟩ := setup
  have := h.room i
  have := input.size
  obtain ⟨t,run,_,out,rest⟩ := Vector.normalizeAt_spec (x := x) ⟨one,size⟩ base
    (by omega : n < 2^w) (by omega) (fun j => (congrFun mem _).trans (input.data j))
  exact ⟨_,run,out,rest⟩

end MatrixAlgorithms.Workspace
