import Algorithms.Graph.Energy.Scan

/-! A single Frontier program computes xᵀLx directly on the edge list. The
encoding stores the endpoints, weights and vector, never products or L. -/
namespace GraphAlgorithms
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open MatrixAlgorithms (Vec D Block Cells initial)
noncomputable section

/-- A subroutine for callers with live data beyond the input. Register 11 is
the output pointer. Initialize both zero registers explicitly on every call. -/
def energyAt : Block :=
  .seq (.seq (.op (.const 0 (.word 0))) (.op (.const 2 (.word 0)))) <|
    .seq (.seq Energy.setup (.loop Scan.test Energy.body)) (.op (.store 11 4))

open RAMLib in
theorem energyAt_spec (a : EnergyInput) {w out : ℕ} {s : D} (wide : 6 ≤ w)
    (fit : InputFits w a.cells) (stored : OutputsSlice s.mem 0 a.cells)
    (ptr : s.regs 11 = .inl out) (room : out < 2^w) :
    ∃ t, ExecWithin w energyAt s t (17*a.m + 13) ∧ Frame (M := real) Set.univ {out} s t ∧
      t.mem out = .inr (energy a) ∧ t.regs 11 = .inl out := by
  have init := (RAMLib.Algebraic.exec_word (s := s) (dst := 0) (Nat.two_pow_pos w)).seq
    (RAMLib.Algebraic.exec_word (dst := 2) (Nat.two_pow_pos w))
  have read := Energy.setup_spec.compFrame Energy.loop_spec
  obtain ⟨d, run, ⟨_, val⟩, frame⟩ := read w a ((s.set 0 (.inl 0)).set 2 (.inl 0))
    ⟨wide, fit.1, rfl, rfl, stored⟩
  have output : d.regs 11 = .inl out := (Frame.reg_of_untouched run 11 (by
    simp [Energy.setup, Energy.body, Energy.readVertex, loadAt, Frame.destination])).trans ptr
  have save := Exec.store (x := d) (addr := 11) (src := 4) (a := out) (k := w)
    (by simp [real, model, address, output, room])
    (by simp [real, model, admissible, val])
  refine ⟨d.write out (d.regs 4), (init.within.seq (run.seq save.within)).mono ?_,
    ⟨by simp, ?_⟩, by simp [Data.write, val, energy], output⟩
  · simp only [id]; omega
  · intro i hi
    exact (Function.update_of_ne hi _ _).trans (frame.mem i (by simp))

/-- The same flat program works for all graph dimensions and fitting widths. -/
def energyProgram := (Scan.program Energy.setup Energy.body).program 0

/-- Only cell zero can change. The last halt belongs to the assembled program. -/
theorem energy_spec : RAMLib.Realizes (Scan.program Energy.setup Energy.body) Energy.entry
    (RAMLib.Algebraic.slice 0 encReal) energy (fun a => 17*a.m+11)
    (RAMLib.Frame Set.univ {0}) := by
  have h := Energy.setup_spec.compFrame
    (Energy.loop_spec.compFrame (RAMLib.Algebraic.storeScalar 0 4))
  simp only [Set.union_empty, Set.union_self, Set.empty_union, Function.comp_id, id] at h
  exact h.mono (fun a => by omega)

theorem energy_time (a : EnergyInput) (w : ℕ) (wide : 6 ≤ w) (hi : InputFits w a.cells) :
    ∃ t, ExecutesSlice (M := real) w energyProgram (.initList (.inl 0) a.cells)
      (encReal.encode (energy a)) t ∧ t ≤ 17*a.m+12 := by
  have pc : (Scan.program Energy.setup Energy.body).size < 2^w :=
    lt_of_lt_of_le (by decide : (Scan.program Energy.setup Energy.body).size < 2^6)
      (Nat.pow_le_pow_right (by decide) wide)
  exact energy_spec.executesSlice (a := a) (s := initial a.cells) (Energy.entry_init a wide hi) pc

/-- Only the edge list is scanned. The whole input must fit in memory,
including when the graph has isolated vertices and no edges. -/
theorem energy_work : RealComputableInO energy (· + 1) EnergyInput.m := by
  apply energy_spec.work (k := 6) (c := 17) (by decide) (by decide) (by decide)
  · exact fun a _ hw => Energy.entry_init a ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hw)
  · intro a; omega

/-- Live destination pointer, with two explicit register initializations. -/
alias energy_call := energyAt_spec

/-- Assembled execution, including halt. -/
alias energy_run := energy_time

namespace Cut
instance instRealEncodableInstance : RealEncodable Instance := ⟨(EnergyInput.raw.comap EnergyInput.pack
  EnergyInput.injective).comap input injective⟩

/-- The caller supplies the membership vector. Switching the specification
uses an equality proof and leaves the executable and its bound unchanged. -/
theorem capacity_work : RealComputableInO (fun a : Instance => capacity a.graph a.side)
    (· + 1) Instance.m := by
  refine RAMLib.Algebraic.view energy_work input (fun _ => rfl) ?_
  intro a
  rw [← energy_eq_capacity]
  rfl

end Cut
end
end GraphAlgorithms
