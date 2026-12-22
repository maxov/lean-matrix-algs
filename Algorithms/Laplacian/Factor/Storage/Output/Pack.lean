import Algorithms.Laplacian.Factor.Storage.Build
import Algorithms.Matrix.Sparse.Compact

/-! Copy sparse factors forward into the now unused ticket region. -/
namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

open MatrixAlgorithms.SparseFactor MatrixAlgorithms.Operator
variable {w n z f B p : ℕ} {s t : D} {l : List (Edit n)} {d : Vec n}

def packEdits : Block :=
  .seq (.op (.alu .wordAdd 4 ![4,1])) <| .seq (Kernel.copy 12) <|
  .seq (.op (.alu .wordSub 4 ![4,1])) COO.compact

theorem packEdits_spec (h : Bounds s l.length) (base : s.regs 4 = .inl p)
    (row : s.regs 12 = .inl (dst f)) (col : s.regs 13 = .inl (src f B))
    (weights : s.regs 20 = .inl (val f B))
    (data : Edits f B l s) (cap : l.length ≤ B) (sep : p+3 ≤ f)
    (fit : piv f B+n < 2^w) :
    ∃ t, Exec w packEdits s t (21*l.length+20) ∧ t.regs 4 = .inl (p+COO.height l.length) ∧
      OutputsSlice t.mem p (COO.triplesEnc.encode (entries l).triples) ∧
      (∀ j, Protected j → j ≠ 4 → t.regs j = s.regs j) ∧ Outside s t p (COO.height l.length) := by
  have a : dst f = f+1 := rfl
  have b : src f B = dst f+B := rfl
  have c : val f B = src f B+B := rfl
  have e : piv f B = val f B+B := rfl
  have step := exec_wordAdd (dst := 4) base h.one (by omega : p+1 < 2^w)
  let u := s.set 4 (.inl (p+1))
  obtain ⟨y,run,_,rows,keep,mem⟩ := copy_spec (s := u) (p := p+1) (src := 12)
    (z := fun i => .inl ((entries l).row i).val) ⟨h.one,h.len⟩ rfl row (by decide)
    (by omega : l.length < 2^w) (by omega) (by omega) (by omega) data.row
    (fun i => decide_eq_true (((entries l).row i).isLt.trans (by omega)))
  have save (j : Reg) (hj : Protected j) (ne : j ≠ 4) : y.regs j = s.regs j :=
    (keep _ hj).trans (Function.update_of_ne ne _ _)
  have hy : Bounds y l.length := ⟨(save 1 (by decide) (by decide)).trans h.one,
    (save 2 (by decide) (by decide)).trans h.len⟩
  let g := y.set 4 (.inl p)
  have ret := back (s := y) (a := 4) (r := 4) (i := p) (j := 1)
    ((keep 4 (by decide)).trans rfl) hy.one (by omega : p+1 < 2^w)
  have mat : COO.Arrays g (p+1) (src f B) (val f B) (entries l) :=
    ⟨rows,fun i => (mem _ (by omega)).trans (data.col i),
      fun i => (mem _ (by omega)).trans (data.weight i)⟩
  obtain ⟨t,finish,last,out,kt,mt⟩ := COO.compact_spec (s := g) (p := p)
    ⟨hy.one,hy.len⟩ rfl ((save 13 (by decide) (by decide)).trans col)
    ((save 20 (by decide) (by decide)).trans weights) mat (by omega) (by omega) (by omega)
    (by omega : val f B+l.length < 2^w) (by omega)
  rw [show 21*l.length+20 = 1+((1+(l.length*7+2))+(1+(14*l.length+15))) by omega]
  refine ⟨_,step.seq (run.seq (ret.seq finish)),last,out,fun j hj ne =>
    (kt j hj ne).trans ((Function.update_of_ne ne _ _).trans (save j hj ne)),?_⟩
  intro j hj
  exact (mt j hj).trans (mem _ (by unfold COO.height COO.weights COO.columns at hj; omega))

end
end GraphAlgorithms.Elim.Incidence.Machine
