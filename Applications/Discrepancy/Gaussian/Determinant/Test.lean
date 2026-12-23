import Applications.Discrepancy.Gaussian.Determinant.Read

/-! Scan the first column and retain the last nonzero pivot and
the corresponding cofactor sign. Any nonzero pivot has the same
determinant identity, so this scan also handles ties. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k lo hi : ℕ} {s a t : X}
    {x y z : G} {A : Table n} {B : Table (n+1)} {c : Fin (n+1)}

def Selected (s : X) (B : Table (n+1)) (c : Fin (n+1)) :=
  B c 0 ≠ (0,0) ∧ s.regs 20 = .inl c.val ∧ Pair s 18 19 (B c 0) ∧
    s.regs 28 = .inr ((-1:ℚ)^c.val)

def Candidate (s : X) (B : Table (n+1)) (j : ℕ) :=
  (s.regs 20 = .inl (n+1) ∧ ∀ i : Fin (n+1), i.val < j → B i 0 = (0,0)) ∨
    ∃ c, Selected s B c

def take : Prog :=
  .seq (.op (.copy 18 8)) <| .seq (.op (.copy 19 9)) <|
  .seq (.op (.copy 20 3)) (.op (.copy 28 29))

def update : Prog := .branch (.test .lt ![30,12]) take .skip

theorem update_spec (h : Candidate s B c.val) (idx : s.regs 3 = .inl c.val)
    (sign : s.regs 29 = .inr ((-1:ℚ)^c.val)) (zero : s.regs 30 = .inr 0)
    (v : Pair s 8 9 (B c 0)) (mag : s.regs 12 = .inr (sq (B c 0))) (fit : n+1 < 2^w) :
    ∃ t, ExecWithin w update s t 5 ∧ Candidate t B (c.val+1) := by
  have test := lt_eval w zero mag
  by_cases ne : B c 0 ≠ (0,0)
  · have run : Exec w take s ((((s.set 18 (.inr (B c 0).1)).set 19 (.inr (B c 0).2)).set
        20 (.inl c.val)).set 28 (.inr ((-1:ℚ)^c.val))) 4 :=
      thenDo 3 (move v.1) <| thenDo 2 (move (f := (B c 0).2) (by exact v.2)) <|
        thenDo 1 (exec_copy (n := c.val) (by exact idx) (c.isLt.trans fit))
          (move (f := (-1:ℚ)^c.val) (by exact sign))
    exact ⟨_,.branch_pos (test.trans (by simp [sq_pos,ne])) run.within,
      Or.inr ⟨c,ne,rfl,⟨rfl,rfl⟩,rfl⟩⟩
  · have miss : Exec w update s s 2 :=
      .branch_neg (n := 0) (test.trans (by simp [sq_pos,ne])) .skip
    refine ⟨_,miss.within.mono (by decide),?_⟩
    rcases h with ⟨reg,no⟩|yes
    · refine Or.inl ⟨reg,fun i hi => ?_⟩
      by_cases e : i = c
      · exact e.symm ▸ not_not.mp ne
      · exact no i (by omega)
    · exact Or.inr yes

theorem Candidate.keep {R : Set (Fin 48)} (g : Candidate s B i) (f : Frame R ∅ s t)
    (ok : 18 ∉ R ∧ 19 ∉ R ∧ 20 ∉ R ∧ 28 ∉ R) : Candidate t B i := by
  rcases g with ⟨reg,no⟩|⟨c,ne,idx,v,sign⟩
  · exact Or.inl ⟨(f.reg _ ok.2.2.1).trans reg,no⟩
  · exact Or.inr ⟨c,ne,(f.reg _ ok.2.2.1).trans idx,v.keep f ok.1 ok.2.1,
      (f.reg _ ok.2.2.2).trans sign⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM
