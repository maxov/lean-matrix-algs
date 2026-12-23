import Applications.Cut.Nonuniform.Batch.Start

/-! The packed factor is already a transposed table. Retain its actual
pointer and dimension, without copying it or reordering coordinates. -/
namespace SC.BatchRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.TrialRAM (X Prog bank view lift high low)
open SC.Scores (Q)
open MatrixAlgorithms.Dense (flat flat_apply)

variable {n w p q i j t : ℕ} {s b c : X} {a : Input}

abbrev Stored (s : X) (w : ℕ) (a : Input) :=
  ArrayAt (view s) w (startFactor a) (flat (Project.matrix (factor a.A).2))

structure Factored (s : X) (w : ℕ) (a : Input) : Prop where
  loc : Locations s a
  ptr : s.regs 8 = .inl (startFactor a)
  dim : s.regs 9 = .inl (factor a.A).1
  data : Stored s w a
  free : low a.n ≤ startFactor a
  payload : OutputsSlice s.mem (destination a) (cells a)

def factorize : Prog := .seq start (lift GramRAM.loop)
def factorCost (a : Input) :=
  initCost a+(a.n*(GramRAM.stageCost a.n (GramRAM.width a.toInput)+2)+2)

theorem factorize_spec (zero : s.regs 0 = .inl 0)
    (input : OutputsSlice s.mem 0 (encoding.encode a)) (fit : Fits w a) :
    ∃ b, ExecWithin w factorize s b (factorCost a) ∧ Factored b w a := by
  obtain ⟨b,prepare,loc,h,g⟩ := start_spec zero input fit
  obtain ⟨d,run,_,ptr,dim,out,le,eq,_,away⟩ := GramRAM.run_spec a.toInput h.header h.data
    h.ptr h.count fit.top
  let c := Registers.merge bank b d
  have stored : Stored c w a := by
    refine ⟨eq.trans_lt fit.top,?_⟩
    intro u
    have e : u.modNat.val+a.n*u.divNat.val = u.val := congrArg Fin.val
      (finProdFinEquiv.apply_symm_apply u)
    have cell := out u.divNat u.modNat
    rw [e] at cell
    exact cell
  refine ⟨_,prepare.within.seq (Registers.within bank run),loc.keep (high b d),
    (Registers.read bank b d 8).trans ptr,(Registers.read bank b d 9).trans dim,stored,
    (low_le a).trans le,?_⟩
  intro i hi
  have upper : ceiling a ≤ destination a+i := by unfold destination; omega
  exact (away _ upper).trans (g i hi)

end SC.BatchRAM
