module
public import CslibFrontier.Computability.GenericRAM.Structured
import all CslibFrontier.Computability.GenericRAM.Structured

/-! A compiled block never branches before its entry point. The bound
is syntactic and does not assume that its execution terminates. -/
@[expose] public section
namespace RAMLib
open Cslib.GenericRAM
variable {M : Model} {r pc lo : ℕ} {i : Instr M r}

def TargetsFrom (lo : ℕ) : Instr M r → Prop
  | .jump j | .branch _ j => lo ≤ j
  | _ => True

theorem targetsFrom_assemble (c : Code M r) (h : lo ≤ pc) (mem : i ∈ c.assemble pc) :
    TargetsFrom lo i := by
  induction c generalizing pc with
  | skip => simp [Code.assemble,Cslib.Program.Code.assemble] at mem
  | op o =>
    have he : i = .op o := by simpa [Code.assemble,Cslib.Program.Code.assemble] using mem
    subst i
    trivial
  | seq c d hc hd =>
    simp only [Code.assemble,Cslib.Program.Code.assemble,List.mem_append] at mem
    exact mem.elim (hc h) (hd (h.trans (Nat.le_add_right ..)))
  | branch t pos neg hp hn =>
    simp only [Code.assemble,Cslib.Program.Code.assemble,List.mem_cons,List.mem_append] at mem
    rcases mem with (rfl|mem)|rfl|mem
    · exact h.trans (by omega)
    · exact hn (by omega) mem
    · exact h.trans (by omega)
    exact hp (by omega) mem
  | loop t body ih =>
    simp only [Code.assemble,Cslib.Program.Code.assemble,List.mem_cons,List.mem_append,
      List.not_mem_nil,or_false] at mem
    rcases mem with (rfl|rfl|mem)|rfl
    · exact h.trans (by omega)
    · exact h.trans (by omega)
    · exact ih (by omega) mem
    exact h
  | loopUntil t body ih =>
    simp only [Code.assemble,Cslib.Program.Code.assemble,List.mem_cons,List.mem_append,
      List.not_mem_nil,or_false] at mem
    rcases mem with (rfl|mem)|rfl
    · exact h.trans (by omega)
    · exact ih (by omega) mem
    exact h

theorem TargetsFrom.next {k : M.Config} {p : Program M r} {x y : State M r}
    (h : TargetsFrom lo i) (get : p[x.pc]? = some i) (le : lo ≤ x.pc)
    (go : Next k p x y) : lo ≤ y.pc := by
  unfold Next step at go
  rw [get] at go
  cases i <;> simp only [TargetsFrom] at h <;>
    simp only [Outcome.continue] at go <;> split at go <;> grind

end RAMLib

namespace RAMLib
open Cslib.GenericRAM

theorem assemble_no_halt {M : Model} {r : ℕ} (c : Code M r) (pc : ℕ) (out : Fin r) :
    Instr.halt out ∉ c.assemble pc := by
  induction c generalizing pc <;>
    simp_all [Code.assemble,Cslib.Program.Code.assemble]

end RAMLib
