import Algorithms.Machine.Compilation.Compiler.WriteOutput
import Mathlib.Data.Fintype.Prod

/-! One finite binary machine per fixed wire program. The extra
labels load the input and emit the output, respectively. -/
namespace BitComplexity.Wire
open Turing Stack
noncomputable section


namespace Fragment

abbrev Phase (p : Fragment) := Option (Option p.Labels)

def layout (p : Fragment) :=
  p.place (Q := p.Phase) (fun i => some (some i)) (some none)

def rows (p : Fragment) : p.Phase → Row p.Phase
  | none => drain none p.layout.1
  | some none => writer (some none)
  | some (some i) => p.layout.2 i

theorem linked (p : Fragment) : Linked p.rows p p.layout.1 (some none) :=
  ⟨fun i => some (some i),rfl,fun _ => rfl⟩

end Fragment

abbrev States (p : Op) := Control 3 Bool (emit p).Phase

def compile (p : Op) : MultiTapeTM 3 Bool (States p) :=
  machine none (table (emit p).rows)

theorem finite (p : Op) : Finite (States p) := by
  have : Fintype (States p) := inferInstance
  infer_instance

def io (d e : Word) := 4*d.length+2+2*(e.length+1)

def Executes (p : Op) (d e : Word) (n : ℕ) :=
  (compile p).runFrom ((compile p).initCfg d) (n + io d e) = done d e (emit p).Phase

theorem execute {p d e l} (h : Run p d e l) :
    ∃ n ≤ ticks l, Executes p d e n := by
  obtain ⟨n,le,run⟩ := simulate h (emit p).linked
  have load := read_input (t := (emit p).rows) (i := none) (j := (emit p).layout.1) rfl d
  have output := write_output (t := (emit p).rows) (j := some none) rfl none d e []
  refine ⟨n,le,?_⟩
  unfold Executes compile
  rw [show n + io d e = (4*d.length+2+n) + 2*(e.length+1) by unfold io; omega,
    MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_add,load,run none d]
  exact output

end
end BitComplexity.Wire
