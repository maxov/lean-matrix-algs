import Applications.Discrepancy.Projection.Columns.Result

/-! The original weights, constraints and energy matrix stay below
the projector workspace. Append the two products and the result. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
open Matrix MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p q r w b i j k : ℕ} {s t a : X}
    {J : Matrix (Fin n) (Fin d) ℚ} {v : Fin d → ℚ}
    {E P : Matrix (Fin d) (Fin d) ℚ} {c : Fin d}

def energyBase (n d : ℕ) := afterRows n d + 3
def base (n d : ℕ) := energyBase n d+d*d
def jp (p d : ℕ) := p+d*d
def ep (p n d : ℕ) := jp p d+n*d
def resultBase (p n d : ℕ) := ep p n d+d*d
def endPtr (p n d : ℕ) := resultBase p n d+3+d

structure Space (w p n d : ℕ) : Prop where
  sep : base n d ≤ p
  room : endPtr p n d < 2^w
  rows : n < 2^w
  terms : n*d*d < 2^w
  cube : d*d*d < 2^w

structure Head (s : X) (p n d : ℕ) : Prop where
  one : s.regs 25 = .inl 1
  rows : s.regs 26 = .inl n
  cols : s.regs 27 = .inl d
  src : s.regs 28 = .inl (RAM.src d)
  cost : s.regs 29 = .inl (energyBase n d)
  ptr : s.regs 38 = .inl p
  ker : s.regs 39 = .inl (jp p d)
  energy : s.regs 40 = .inl (ep p n d)
  dst : s.regs 41 = .inl (resultBase p n d+3)

def setup : Prog :=
  .seq (.op (.alu .wordAdd 5 ![27,25])) <| .seq (.op (.load 26 5)) <|
  .seq (.op (.const 6 (.word 3))) <| .seq (.op (.alu .wordAdd 28 ![5,6])) <|
  .seq (.op (.alu .wordMul 7 ![26,27])) <| .seq (.op (.alu .wordMul 8 ![27,27])) <|
  .seq (.op (.alu .wordAdd 29 ![28,7])) <| .seq (.op (.alu .wordAdd 29 ![29,6])) <|
  .seq (.op (.alu .wordAdd 39 ![38,8])) <| .seq (.op (.alu .wordAdd 40 ![39,7])) <|
  .seq (.op (.alu .wordAdd 41 ![40,8])) (.op (.alu .wordAdd 41 ![41,6]))

theorem setup_spec (h : Space w p n d) (one : s.regs 25 = .inl 1) (cols : s.regs 27 = .inl d)
    (ptr : s.regs 38 = .inl p) (rows : s.mem (d+1) = .inl n) :
    ∃ t, Exec w setup s t 12 ∧ Head t p n d ∧ t.mem = s.mem := by
  have fit := h.room
  have sep := h.sep
  unfold endPtr resultBase ep jp at fit
  unfold base energyBase afterRows src at sep
  have hd : d < 2^w := by omega
  refine ⟨_,thenDo 11 (exec_wordAdd cols one (by omega)) <|
    thenDo 10 (exec_read (a := d+1) (v := .inl n) rfl (by exact rows) (by omega)
      (decide_eq_true h.rows)) <|
    thenDo 9 (exec_word (by omega : 3 < 2^w)) <|
    thenDo 8 (exec_wordAdd (u := d+1) (v := 3) rfl rfl (by omega)) <|
    thenDo 7 (exec_wordMul (i := n) (j := d) rfl (by exact cols) h.rows hd (by omega)) <|
    thenDo 6 (exec_wordMul (i := d) (j := d) (by exact cols) (by exact cols) hd hd (by omega)) <|
    thenDo 5 (exec_wordAdd (u := src d) (v := n*d) rfl rfl (by unfold src; omega)) <|
    thenDo 4 (exec_wordAdd (u := afterRows n d) (v := 3) rfl rfl (by unfold afterRows src; omega)) <|
    thenDo 3 (exec_wordAdd (u := p) (v := d*d) (by exact ptr) rfl (by omega)) <|
    thenDo 2 (exec_wordAdd (u := jp p d) (v := n*d) rfl rfl (by unfold jp; omega)) <|
    thenDo 1 (exec_wordAdd (u := ep p n d) (v := d*d) rfl rfl (by unfold ep jp; omega))
      (exec_wordAdd (u := resultBase p n d) (v := 3) rfl rfl (by unfold resultBase ep jp; omega)),
    ⟨one,rfl,cols,rfl,rfl,ptr,rfl,rfl,rfl⟩,rfl⟩

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
