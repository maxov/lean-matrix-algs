module
public import Algorithms.Machine.Algebraic.Spill.Compute
public import Algorithms.Machine.Algebraic.Spill.Memory

/-! A successful algebraic RAM routine can execute in a private interval
on six registers, with at most ten target instructions per source step.
This includes branches, both loop forms and their final tests. -/
public section
namespace RAMLib.Algebraic.Spill
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
local notation "M" => model K less
variable {r w v p : ℕ} {x y : Data (model K less) r} {s t : Data (model K less) 6} {frame : ℕ → ℕ ⊕ K}

theorem Holds.instruction (h : Holds w v p frame x s) {a : Op M r}
    (run : a.eval w x = some y) :
    ∃ t, ExecWithin v (step a) s t 10 ∧ Holds w v p frame y t := by
  cases a <;> simp only [Op.eval,model,Data.put,Data.move,Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some,Option.some.injEq] at run
  · obtain ⟨_,eq,ok,rfl⟩ := run
    obtain ⟨_,e,o⟩ := h.literal _ _ eq ok
    exact ⟨_,⟨4,by decide,e⟩,o⟩
  · obtain ⟨ok,rfl⟩ := run
    obtain ⟨_,read,h',eq,_⟩ := h.fetch_slot 5 (by decide) ok
    obtain ⟨_,out,o⟩ := h'.save_slot _ eq ok
    exact ⟨_,⟨6,by decide,read.seq out⟩,o⟩
  · obtain ⟨_,⟨valid,eq⟩,ok,rfl⟩ := run
    obtain ⟨_,e,o⟩ := h.compute _ _ _ valid eq ok
    exact ⟨_,⟨10,le_rfl,e⟩,o⟩
  · obtain ⟨_,addr,ok,rfl⟩ := run
    obtain ⟨_,e,o⟩ := h.read_mem _ addr ok
    exact ⟨_,⟨8,by decide,e⟩,o⟩
  obtain ⟨_,addr,ok,rfl⟩ := run
  obtain ⟨_,e,o⟩ := h.write_mem addr ok
  exact ⟨_,⟨8,by decide,e⟩,o⟩

theorem simulation :
    Lowering.Simulates (@instructionSet M w r) (@instructionSet M v 6)
      compiler (Holds w v p frame) 9 :=
  ⟨fun _ _ _ _ e h => h.instruction e,fun _ _ _ e h => h.guard e,fun _ _ _ e h => h.guard e⟩

theorem run (h : Holds w v p frame x s) {c : Code M r} {n : ℕ}
    (exec : ExecWithin w c x y n) :
    ∃ t, ExecWithin v (compiler.compile c) s t (10*n) ∧ Holds w v p frame y t := by
  obtain ⟨_,le,e⟩ := exec
  obtain ⟨t,go,out⟩ := simulation.run e h
  exact ⟨t,go.mono (Nat.mul_le_mul_left _ le),out⟩

end RAMLib.Algebraic.Spill
