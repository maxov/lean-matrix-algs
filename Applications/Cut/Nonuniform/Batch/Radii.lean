import Applications.Cut.Nonuniform.Batch.Distance

/-! The count and the order of the radii come from enumeration on
the computed matrix. Save the count for addressing both sign blocks. -/
namespace SC.BatchRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.TrialRAM (X Prog bank view lift high low)
open SC.Scores (Q)
open MatrixAlgorithms.Dense (flat flat_apply)

variable {n w p q i j t : ℕ} {s b c : X} {a : Input}


structure Ready (s : X) (w : ℕ) (a : Input) : Prop extends Cache s w a where
  count : s.regs 31 = .inl (scales a)
  data : Table s w a
  radii : ArrayAt (view s) w (ceiling a) (Radii.atRank (dist a))

theorem afterScales (a : Input) : ceiling a+scales a ≤ destination a := by
  unfold destination scales
  have := Radii.card_le (dist a)
  omega

theorem Fits.radius (h : Fits w a) : ceiling a+scales a < 2^w :=
  (afterScales a).trans_lt ((Nat.le_add_right _ (count a)).trans_lt h.pre)

theorem Fits.count (h : Fits w a) : scales a < 2^w :=
  (Nat.le_add_left ..).trans_lt h.radius

def params : Prog :=
  .seq (.op (.copy 1 29)) <| .seq (.op (.alu .wordMul 2 ![30,30])) <|
  .seq (.op (.const 4 (.word 4))) <| .seq (.op (.alu .wordAdd 4 ![4,30])) (.op (.copy 5 32))

def enumerate : Prog :=
  .seq params (.seq (lift Radii.enumerate) (.op (.copy 31 12)))

def enumCost (a : Input) := 5+(Radii.cost a.n (scales a)+1)

theorem enumerate_spec (h : Cache s w a) (g : Table s w a) :
    ∃ b, ExecWithin w enumerate s b (enumCost a) ∧ Ready b w a := by
  have t := h.fit.table
  unfold MeshRAM.table at t
  have start : ∃ b, Exec w params s b 5 ∧ (view b).regs 1 = .inl 1 ∧
      (view b).regs 2 = .inl (a.n*a.n) ∧ (view b).regs 4 = .inl (MeshRAM.table a.n) ∧
      (view b).regs 5 = .inl (ceiling a) := by
    rw [show MeshRAM.table a.n = 4+a.n by unfold MeshRAM.table; omega]
    exact ⟨_,thenDo 4 (exec_copy h.regs.one (by omega)) <|
      thenDo 3 (exec_wordMul (i := a.n) (j := a.n) (by exact h.regs.dim)
        (by exact h.regs.dim) h.fit.dim h.fit.dim (by omega)) <|
      thenDo 2 (exec_word (by omega : 4 < 2^w)) <|
      thenDo 1 (exec_wordAdd (u := 4) (v := a.n) rfl (by exact h.regs.dim) (by omega))
        (exec_copy (n := ceiling a) (by exact h.regs.top) h.fit.top),rfl,rfl,rfl,rfl⟩
  obtain ⟨b,setup,one,len,src,dst⟩ := start
  have f := Frame.scratch setup.within {1,2,4,5} (by decide)
  have sep : MeshRAM.table a.n+a.n*a.n ≤ ceiling a := by
    apply le_trans _ (above a)
    unfold low MeshRAM.inner MeshRAM.keys
    omega
  obtain ⟨d,run,out⟩ := Radii.enumerate_spec (d := dist a) one len src dst
    (g.keep f.mem_eq) sep h.fit.radius
  let c := Registers.merge bank b d
  have num : c.regs 12 = .inl (scales a) := (Registers.read bank b d 12).trans out.count
  refine ⟨_,setup.within.seq ((Registers.within bank run).seq (exec_copy num h.fit.count).within),
    h.keep ?_ ?_ ?_,rfl,⟨out.data.mat.fit,out.data.mat.cell⟩,h.fit.radius,fun u => out.sent u u.isLt⟩
  · intro i hi live
    have ne : i ≠ 31 := by omega
    exact (Function.update_of_ne ne _ _).trans ((high b d i hi).trans (f.reg i (by simp; omega)))
  · exact fun j _ hj => (out.other j (Or.inl hj)).trans (congrFun f.mem_eq _)
  · exact fun j hj _ => (out.other j (Or.inr ((afterScales a).trans hj))).trans (congrFun f.mem_eq _)

end SC.BatchRAM
