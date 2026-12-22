import Algorithms.Laplacian.Schur.Coalesce.Theory.Size
import Algorithms.Graph.Incidence.Layout
import Algorithms.Matrix.RowMajor.ProductKernel
import Algorithms.Machine.Memory.Scratch

namespace GraphAlgorithms.Coalesce
open MatrixAlgorithms MatrixAlgorithms.Kernel GraphAlgorithms.Elim
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {w n m r c v p q : ℕ} {s t : D} {G : Graph n m}

def offset : Block :=
  .branch (belowLength 9 11)
    (.seq (.op (.alu .wordMul 10 ![15,9])) <|
      .seq (.op (.copy 9 11)) (.op (.alu .wordAdd 9 ![9,10])))
    (.seq (.op (.alu .wordMul 10 ![15,11])) (.op (.alu .wordAdd 9 ![9,10])))

theorem offset_spec (a b : Fin n) (dim : s.regs 15 = .inl n)
    (left : s.regs 9 = .inl a.val) (right : s.regs 11 = .inl b.val)
    (wide : n < 2^w) (fit : n*n < 2^w) :
    ∃ t, Exec w offset s t 4 ∧ t.regs 9 = .inl (finProdFinEquiv (min a b,max a b)).val := by
  have fa := a.isLt.trans wide
  have fb := b.isLt.trans wide
  have cmp := wordLt_eval fa fb left right
  unfold offset
  by_cases h : a < b
  · rw [min_eq_left h.le,max_eq_right h.le]
    have ok := (Dense.offset_lt a b).trans fit
    have hit : (belowLength 9 11).eval w s = some true :=
      cmp.trans (by simp [show a.val < b.val from h])
    refine ⟨_,.branch_pos hit (thenDo 2 (exec_wordMul dim left wide fa (by omega)) <|
      thenDo 1 (exec_copy (n := b.val) (by exact right) fb)
        (exec_wordAdd (u := b.val) (v := n*a.val) rfl rfl ok)),rfl⟩
  rw [min_eq_right (le_of_not_gt h),max_eq_left (le_of_not_gt h)]
  have ok := (Dense.offset_lt b a).trans fit
  have miss : (belowLength 9 11).eval w s = some false :=
    cmp.trans (by simp [show ¬a.val < b.val from h])
  exact ⟨_,.branch_neg miss (thenDo 1 (exec_wordMul dim right wide fb (by omega))
    (exec_wordAdd (u := a.val) (v := n*b.val) (by exact left) rfl ok)),rfl⟩

def contribution : Block :=
  .seq (loadAt 9 10 7 3) <| .seq (loadAt 11 10 5 3) <| .seq (loadAt 8 10 6 3) offset

theorem contribution_spec (mat : COO.Arrays s r c v G.coords) (dim : s.regs 15 = .inl n)
    (row : s.regs 7 = .inl r) (col : s.regs 5 = .inl c) (val : s.regs 6 = .inl v)
    (hr : r+m ≤ 2^w) (hc : c+m ≤ 2^w) (hv : v+m ≤ 2^w)
    (wide : n < 2^w) (fit : n*n < 2^w) (i : Fin m) (cur : s.regs 3 = .inl i.val) :
    ∃ t, Exec w contribution s t 10 ∧ t.regs 9 = .inl (key G i).val ∧
      t.regs 8 = .inr (G.weight i) ∧ t.regs 3 = .inl i.val ∧ Keep s t ∧ t.mem = s.mem := by
  let d := (((((s.set 10 (.inl (r+i.val))).set 9 (.inl (G.src i).val)).set 10
    (.inl (c+i.val))).set 11 (.inl (G.dst i).val)).set 10 (.inl (v+i.val))).set 8 (.inr (G.weight i))
  obtain ⟨t,run,out⟩ := offset_spec (s := d) (G.src i) (G.dst i) dim rfl rfl wide fit
  have f := Frame.scratch run.within {9,10} (by decide)
  have all : Exec w contribution s t 10 :=
    thenDo 8 (exec_loadWordAt row cur (by omega) ((G.src i).isLt.trans wide) (mat.row i)) <|
    thenDo 6 (exec_loadWordAt (a := c) (i := i.val) (by exact col) (by exact cur) (by omega)
      ((G.dst i).isLt.trans wide) (mat.col i)) <|
    thenDo 4 (exec_loadFieldAt (a := v) (i := i.val) (by exact val) (by exact cur)
      (by omega) (mat.weight i)) run
  have g := Frame.scratch all.within {8,9,10,11} (by decide)
  exact ⟨_,all,out,(f.reg 8 (by decide)).trans rfl,(g.reg 3 (by decide)).trans cur,
    fun j hj => g.reg j ((show ∀ j : Reg, Protected j → j ∉ ({8,9,10,11} : Set Reg)
      by decide) j hj),g.mem_eq⟩

end
end GraphAlgorithms.Coalesce
