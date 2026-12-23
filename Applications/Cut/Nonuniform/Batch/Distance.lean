import Applications.Cut.Nonuniform.Batch.Cache

/-! Place the squared distances below the shared factor. The same
four input registers serve both kernels on the transposed table. -/
namespace SC.BatchRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.TrialRAM (X Prog bank view lift high low)
open SC.Scores (Q)
open MatrixAlgorithms.Dense (flat flat_apply)

variable {n w p q i j t : ℕ} {s b c : X} {a : Input}


abbrev Table (s : X) (w : ℕ) (a : Input) :=
  ArrayAt (view s) w (MeshRAM.table a.n) (flat (Matrix.of (dist a)))

def arguments : Prog :=
  .seq (.op (.copy 1 29)) <| .seq (.op (.copy 2 30)) <|
  .seq (.op (.copy 3 41)) (.op (.copy 4 40))

theorem Fits.coord (h : Fits w a) : (factor a.A).1 < 2^w := (factor_le a).trans_lt h.top

theorem Fits.table (h : Fits w a) : MeshRAM.table a.n+a.n*a.n < 2^w := by
  have := (above a).trans_lt h.top
  unfold low MeshRAM.inner MeshRAM.keys at this
  omega

theorem arguments_spec (h : Cache s w a) :
    ∃ b, Exec w arguments s b 4 ∧ Project.InputAt (view b) w (startFactor a) (factor a.A).2 ∧
      Frame {1,2,3,4} ∅ s b := by
  have le := h.fit.table
  unfold MeshRAM.table at le
  have ptr : startFactor a < 2^w := (Nat.sub_le ..).trans_lt h.fit.top
  have aux : ∃ b, Exec w arguments s b 4 ∧ Project.InputAt (view b) w (startFactor a) (factor a.A).2 :=
    ⟨_,thenDo 3 (exec_copy h.regs.one (by omega)) <|
      thenDo 2 (exec_copy (n := a.n) (by exact h.regs.dim) h.fit.dim) <|
      thenDo 1 (exec_copy (n := (factor a.A).1) (by exact h.regs.len) h.fit.coord)
        (exec_copy (n := startFactor a) (by exact h.regs.ptr) ptr),
      rfl,rfl,rfl,rfl,h.fit.dim,h.fit.coord,h.stored.keep rfl⟩
  obtain ⟨b,run,mat⟩ := aux
  exact ⟨b,run,mat,Frame.scratch run.within _ (by decide)⟩

def measure : Prog :=
  .seq (.op (.alu .wordMul 8 ![30,30])) <| .seq (.op (.const 9 (.word 4))) <|
  .seq (.op (.alu .wordAdd 9 ![9,30])) (.seq arguments (lift Project.measure))

def measureCost (a : Input) := 1+(1+(1+(4+Project.distCost a.n (factor a.A).1)))

theorem measure_spec (h : Cache s w a) :
    ∃ b, Exec w measure s b (measureCost a) ∧ Cache b w a ∧ Table b w a := by
  have room := h.fit.table
  unfold MeshRAM.table at room
  let d := ((s.set 8 (.inl (a.n*a.n))).set 9 (.inl 4)).set 9 (.inl (4+a.n))
  have k : Fixed s d := by
    intro i hi _
    simp [d,Data.set,show i ≠ 9 by omega,show i ≠ 8 by omega]
  obtain ⟨b,setup,g,f⟩ := arguments_spec
    (h.keep k (fun _ _ _ => rfl) (fun _ _ _ => rfl))
  have hb := h.keep (b := b) (fun i hi h' => (f.reg i (by simp; omega)).trans (k i hi h'))
    (fun j _ _ => congrFun f.mem_eq j) (fun j _ _ => congrFun f.mem_eq j)
  have lower : MeshRAM.table a.n+a.n*a.n ≤ low a.n := by
    unfold low MeshRAM.inner MeshRAM.keys
    omega
  have len : (view b).regs 8 = .inl (a.n*a.n) := f.reg 8 (by decide)
  have dst : (view b).regs 9 = .inl (MeshRAM.table a.n) := by
    rw [show MeshRAM.table a.n = 4+a.n by unfold MeshRAM.table; omega]
    exact f.reg 9 (by decide)
  obtain ⟨u,run,_,other,data⟩ := Project.measure_spec g len dst h.fit.table
    (Or.inr (lower.trans h.free))
  have up := above a
  refine ⟨_,(exec_wordMul h.regs.dim h.regs.dim h.fit.dim h.fit.dim (by omega)).seq <|
    (exec_word (by omega : 4 < 2^w)).seq <|
    (exec_wordAdd (u := 4) (v := a.n) rfl (by exact h.regs.dim) (by omega)).seq
      (setup.seq (Registers.exec bank run)),
    hb.keep (fun i hi _ => high b u i hi)
      (fun j hj _ => other _ (Or.inr (lower.trans hj)))
      (fun j hj _ => other _ (Or.inr (by unfold destination at hj; omega))),?_⟩
  exact ⟨data.fit,data.cell⟩

end SC.BatchRAM
