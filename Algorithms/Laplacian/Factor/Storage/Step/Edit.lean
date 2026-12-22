import Algorithms.Laplacian.Factor.Storage.Rows.Scan
import Algorithms.Laplacian.Elimination.Theory.Incidence.Column
import Algorithms.Laplacian.Schur.Machine.Edits

/-! Emit a projected elimination column directly from live copies. Ground
contributes to the pivot sum, but it receives no edit. -/
namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.SparseFactor
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n w f B r c : ℕ} {k : Fin n} {a : Store (n+1)} {s d t : D} {l : List (Edit n)}

abbrev dst (f : ℕ) := f+1
abbrev src (f B : ℕ) := dst f+B
abbrev val (f B : ℕ) := src f B+B
abbrev piv (f B : ℕ) := val f B+B

abbrev Edits (f B : ℕ) (l : List (Edit n)) (s : D) :=
  COO.Arrays s (dst f) (src f B) (val f B) (entries l)

structure Column (a : Store (n+1)) (k : Fin n) (r c f B : ℕ) (s : D) : Prop where
  zero : s.regs 0 = .inl 0
  one : s.regs 1 = .inl 1
  len : s.regs 2 = .inl (degree a.edges k.succ)
  rows : s.regs 4 = .inl (dst f)
  cols : s.regs 5 = .inl (src f B)
  values : s.regs 6 = .inl (val f B)
  total : s.regs 7 = .inr (a.pivot k.succ)
  index : s.regs 12 = .inl k.val
  wt : s.regs 15 = .inl c
  lab : s.regs 16 = .inl r
  labels : Indices s r (endpoint a.edges k.succ)
  weights : Holds s c (Elim.weights a.edges k.succ)
  positive : 0 < degree a.edges k.succ → 0 < a.pivot k.succ

abbrev Spare (i : Reg) := i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 10 ∧ i ≠ 13

def write : Block :=
  .seq (.op (.alu .wordSub 9 ![9,1])) <| .seq (loadAt 10 13 15 3) <|
  .seq (.op (.alu .div 10 ![10,7])) <|
  .seq (storeAt 9 13 4 8) <| .seq (storeAt 12 13 5 8) <|
  .seq (storeAt 10 13 6 8) (.op (.alu .wordAdd 8 ![8,1]))

theorem write_spec (h : Column a k r c f B s) (table : Edits f B l s)
    (count : s.regs 8 = .inl l.length) (j : Fin (degree a.edges k.succ))
    (cur : s.regs 3 = .inl j.val) (label : s.regs 9 = .inl (endpoint a.edges k.succ j).val)
    (ne : endpoint a.edges k.succ j ≠ 0)
    (cap : l.length < B) (sep : c+degree a.edges k.succ ≤ f) (fit : piv f B < 2^w)
    (wide : n+1 < 2^w) :
    let e : Edit n := ⟨(endpoint a.edges k.succ j).pred ne,k,
      weights a.edges k.succ j / a.pivot k.succ,
      fun eq => (endpoint_ok a.edges k.succ j).1 (by simpa using congrArg Fin.succ eq)⟩
    ∃ t, Exec w write s t 11 ∧ t.regs 8 = .inl (l.length+1) ∧ Edits f B (l++[e]) t ∧
      (∀ i, Spare i → t.regs i = s.regs i) ∧ Outside s t (dst f) (3*B) := by
  have positive := h.positive (Nat.zero_lt_of_lt j.isLt)
  let x := endpoint a.edges k.succ j
  have ok : x.val ≠ 0 := fun eq => ne (Fin.ext eq)
  have lx := x.isLt
  have a₁ : src f B = dst f+B := rfl
  have a₂ : val f B = src f B+B := rfl
  have a₃ : piv f B = val f B+B := rfl
  have a₀ : dst f = f+1 := rfl
  let e : Edit n := ⟨x.pred ne,k,weights a.edges k.succ j / a.pivot k.succ,
    fun eq => (endpoint_ok a.edges k.succ j).1 (by simpa [x] using congrArg Fin.succ eq)⟩
  have data := Schur.Machine.append_cells table e (by omega) (by omega)
  refine ⟨_,thenDo 10 (exec_wordSub label h.one (by omega) (by omega)) <|
    thenDo 8 (exec_loadFieldAt (a := c) (i := j.val) (by exact h.wt) (by exact cur)
      (by omega) (h.weights j)) <|
    thenDo 7 (exec_div (x := weights a.edges k.succ j) (y := a.pivot k.succ)
      rfl (by exact h.total) positive.ne') <|
    thenDo 5 (exec_storeWordAt (a := dst f) (i := l.length) (j := e.dst.val)
      (by exact h.rows) (by exact count) (by omega) (by decide) rfl (e.dst.isLt.trans (by omega))) <|
    thenDo 3 (exec_storeWordAt (a := src f B) (i := l.length) (j := k.val)
      (by exact h.cols) (by exact count) (by omega) (by decide) (by exact h.index) (by omega)) <|
    thenDo 1 (exec_storeFieldAt (a := val f B) (i := l.length) (x := e.weight)
      (by exact h.values) (by exact count) (by omega) (by decide) rfl)
      (exec_wordAdd (u := l.length) (v := 1) (by exact count) (by exact h.one) (by omega)),
    rfl,⟨data.row,data.col,data.weight⟩,?_,?_⟩
  · intro i hi
    obtain ⟨h8,h9,h10,h13⟩ := hi
    simp [Data.set,Data.write,h8,h9,h10,h13]
  intro i hi
  simp [Data.set,Data.write,show i ≠ dst f+l.length by omega,
    show i ≠ src f B+l.length by omega,show i ≠ val f B+l.length by omega]

end
end GraphAlgorithms.Elim.Incidence.Machine
