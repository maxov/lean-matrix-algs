import Algorithms.Matrix.Indexed.PairTable
import Algorithms.Matrix.Workspace.Output

/-! Expand a resident sparse pattern into a separate page. Both the
signed matrix and the source indices read the same input page. -/
noncomputable section
namespace MatrixAlgorithms.Workspace
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
open Indexed.PairRows
variable {m n w a : ℕ} {xs : List (Fin n × Fin m)} {v : Fin n → ℝ}
  {i j : Page} {b : ℝ} {s : Machine} {x z : Slot}

def pairArgs (i j : Page) (x z : Slot) : List (Reg × Slot) :=
  [(1,33),(4,slot j),(5,slot i),(15,x),(16,z)]

def pairRows (o : Output) (i j : Page) (x z : Slot) :=
  invokeWith (pairArgs i j x z) o.code

theorem pairRows_spec (o : Output) (ready : Ready w a s) (ne : i ≠ j)
    (wt : get s x = .inr b) (count : get s z = .inl ((xs.filter keep).length*2))
    (src : Packed a s i (coordinateCells xs v))
    (small : 2*n < 2^w) (fit : m < 2^w) (size : (o.cells b xs).length < a) :
    ∃ t, ExecWithin w (pairRows o i j x z) s t (5+o.time xs.length) ∧
      Packed a t j (o.cells b xs) ∧ Changed a s t j := by
  let P := fun mem => OutputsSlice mem (base a j) (o.cells b xs)
  have call : ∀ d : D, d.mem = s.mem →
      (pairArgs i j x z).map (fun r => d.regs r.1) = (pairArgs i j x z).map (fun r => get s r.2) →
      ∃ e, ExecWithin w o.code d e (o.time xs.length) ∧ P e.mem ∧
        UnchangedOutside d e (base a j) a := by
    intro d mem regs
    simp only [pairArgs,List.map_cons,List.map_nil,List.cons.injEq,ready.one,ready.ptr,
      wt,count] at regs
    obtain ⟨one,dest,start,weight,num,_⟩ := regs
    have := ready.room i
    have := ready.room j
    have := src.size
    have := separated a ne
    obtain ⟨t,run,out,rest⟩ := o.spec start dest one weight num
      (by rw [mem]; exact src.data : OutputsSlice d.mem (base a i) (coordinateCells xs v))
      small fit (by omega) (by omega) (by omega)
    exact ⟨t,run,out,fun k hk => rest k (by omega)⟩
  obtain ⟨t,run,out,fr⟩ := page_spec P ready (by simp [pairArgs]) call
  exact ⟨t,run,⟨size,out⟩,fr⟩

end MatrixAlgorithms.Workspace
