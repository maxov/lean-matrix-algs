import Applications.Cut.Nonuniform.Batch.Project

/-! Compute one score row from the raw tape. Every preceding row,
the factor and the input survive the call. -/
namespace SC.BatchRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.TrialRAM (X Prog bank view lift high low)
open SC.Scores (Q)
open MatrixAlgorithms.Dense (flat flat_apply)

variable {n w p q i j t : ℕ} {s b c : X} {a : Input}

variable {u : Fin a.m}

def call : Prog := .seq project TrialRAM.row
def cost (a : Input) := projectCost a+TrialRAM.rowCost (dist a)

theorem call_spec (h : Ready s w a) (idx : s.regs 47 = .inl u.val) :
    ∃ b, ExecWithin w call s b (cost a) ∧ Ready b w a ∧ b.regs 47 = .inl u.val ∧
      ArrayAt (view b) w (row a u.val) (scores a u) ∧
      ∀ j, low a.n ≤ j → j < row a u.val → b.mem j = s.mem j := by
  obtain ⟨b,proj,r,num,g,mem⟩ := project_spec h idx
  have le : rows a ≤ row a u.val := Nat.le_add_right ..
  have sep : TrialRAM.Apart (dist a) (ceiling a) (nextBits a u.val) (row a u.val) :=
    ⟨Or.inl ((earlier a).trans le),Or.inl ((bits_end u).trans le)⟩
  obtain ⟨c,run,k,data,away⟩ := TrialRAM.tape_row (G := a.A) (tape a u) g sep
  have saved := (Frame.registers run {i | i < 40} (by decide)).reg
  have safe : Same b c := by
    intro i hi live
    rcases live with hi' | hi'
    · exact k i hi (by omega)
    · exact saved i hi'.1.not_gt
  have rp := g.rp
  have keep : Protected b c a (row a u.val) := by
    refine ⟨?_,fun j hj lt => away j (Or.inr hj) (Or.inl lt)⟩
    intro j _ lt
    exact away j (Or.inl lt) (Or.inl (by unfold low MeshRAM.inner at rp; omega))
  exact ⟨_,proj.within.seq run,r.keep safe keep le,(saved 47 (by decide)).trans num,
    data,fun j hj lt => (keep.2 j hj lt).trans (mem j hj)⟩

end SC.BatchRAM
