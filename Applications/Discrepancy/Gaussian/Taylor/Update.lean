import Applications.Discrepancy.Gaussian.Taylor.Load

/-! Update the multiplier without recomputing powers or binomial
coefficients. The largest natural converted to the field is m. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Translate
open MatrixDiscrepancy.Gaussian.Exact.Translation
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q i j k : ℕ} {s a t : X} {A : Table n}
    {x : ℚ} {v : Vector G m} {c : Fin m}

def advance : Prog :=
  .seq (.op (.alu .wordAdd 3 ![3,35])) <| .seq (.op (.alu .wordSub 15 ![3,39])) <|
  .seq (.op (.alu .toField 16 ![3])) <| .seq (.op (.alu .toField 15 ![15])) <|
  .seq (.op (.alu .mul 8 ![8,38])) <| .seq (.op (.alu .mul 8 ![8,16]))
    (.op (.alu .div 8 ![8,15]))

theorem advance_spec (le : j ≤ i) (fit : i+1 < 2^w)
    (idx : s.regs 3 = .inl i) (order : s.regs 39 = .inl j)
    (one : s.regs 35 = .inl 1) (wt : s.regs 8 = .inr (weight x j i)) (arg : s.regs 38 = .inr x) :
    ∃ t, Exec w advance s t 7 ∧ t.regs 3 = .inl (i+1) ∧
      t.regs 8 = .inr (weight x j (i+1)) ∧ Frame {3,8,15,16} ∅ s t := by
  have pos : ((i+1-j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : i+1-j ≠ 0)
  have aux : ∃ t, Exec w advance s t 7 ∧ t.regs 3 = .inl (i+1) ∧
      t.regs 8 = .inr (weight x j (i+1)) := by
    rw [weight_next x le]
    exact ⟨_,thenDo 6 (exec_wordAdd idx one fit) <|
      thenDo 5 (exec_wordSub (i := i+1) (j := j) rfl (by exact order) fit (by omega)) <|
      thenDo 4 (exec_toField (i := i+1) rfl fit) <|
      thenDo 3 (exec_toField (i := i+1-j) rfl (by omega)) <|
      thenDo 2 (exec_mul (x := weight x j i) (y := x) (by exact wt) (by exact arg)) <|
      thenDo 1 (exec_mul (x := weight x j i*x) (y := ((i+1 : ℕ) : ℚ)) rfl rfl)
        (exec_div (x := weight x j i*x*((i+1 : ℕ) : ℚ)) rfl rfl pos),rfl,rfl⟩
  obtain ⟨_,run,k,z⟩ := aux
  exact ⟨_,run,k,z,Frame.scratch run.within _ (by decide)⟩

theorem Input.keep {R : Set (Fin 48)} (g : Input s w p q v x) (f : Frame R ∅ s t)
    (ok : 33 ∉ R ∧ 35 ∉ R ∧ 36 ∉ R ∧ 37 ∉ R ∧ 38 ∉ R) : Input t w p q v x :=
  ⟨g.toVectors.keep f ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1⟩,(f.reg 38 ok.2.2.2.2).trans g.arg⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Translate
