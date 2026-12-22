import Algorithms.Machine.Record.Project
import Algorithms.Machine.Record.Writer
import Algorithms.Matrix.Sparse.NumberedStream
import Algorithms.Matrix.Vector.Update

/-! Emit a length-prefixed column from a stream of coordinate
records. The input may sit on either side of the output interval. -/
noncomputable section
namespace MatrixAlgorithms.COO.Stream
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {V W : Type} {row : V → ℕ} {col : W → ℕ} {xs : List (V × W × ℝ)}
    {p q w : ℕ} {s : D}

def entry (row : V → ℕ) (col : W → ℕ) (x : V × W × ℝ) : Cells :=
  [.inl (row x.1),.inl (col x.2.1),.inr x.2.2]

def projection : Record.Projection 24 := ⟨5,6,4,1,7,8,9,by decide⟩

def column (j : ℕ) : Block :=
  .seq (Record.emit 4 1 [2]) <| .seq (.op (.copy 5 3)) <|
    .seq (.op (.const 8 (.word j))) projection.project

structure Source (row : V → ℕ) (col : W → ℕ) (xs : List (V × W × ℝ))
    (q : ℕ) (s : D) : Prop extends Bounds s xs.length where
  base : s.regs 3 = .inl q
  stop : s.regs 6 = .inl (q+xs.length*3)
  stride : s.regs 7 = .inl 3
  data : OutputsSlice s.mem q (xs.flatMap (entry row col))

theorem column_spec {lo hi : ℕ} (j : Fin 3) (v : V × W × ℝ → ℕ ⊕ ℝ)
    (atCol : ∀ x, (entry row col x)[j.val]'j.isLt = v x)
    (valid : ∀ x ∈ xs, admissible w (v x) = true)
    (fit : q+xs.length*3 < 2^w) (space : hi < 2^w) (wide : 3 < 2^w)
    (sep : hi ≤ q ∨ q+xs.length*3 ≤ lo) :
    Record.Writer w 4 lo hi (Source row col xs q) (column j.val)
      (.inl xs.length :: xs.map v) (xs.length*7+6) := by
  intro p s low room src ptr
  rw [List.length_cons,List.length_map] at room ⊢
  have small : xs.length < 2^w := by omega
  obtain ⟨u,head,cur,len,keep,frame⟩ := Record.emit_spec (vs := [.inl xs.length]) [2]
    ptr src.one (by decide) (by decide) (by simp; omega : p+([2] : List Reg).length < 2^w)
    (by simp [src.len]) (by simp [Record.Valid,admissible,small])
  have cp := exec_copy (dst := 5) ((keep 3 (by decide)).trans src.base) (by omega : q < 2^w)
  let d := (u.set 5 (.inl q)).set 8 (.inl j.val)
  have idx := exec_word (s := u.set 5 (.inl q)) (dst := 8) (j.isLt.trans wide)
  have size : (xs.flatMap (entry row col)).length = xs.length*3 :=
    Record.cells_length (entry row col) (n := 3) (fun _ => rfl) xs
  have input : OutputsSlice d.mem q (xs.flatMap (entry row col)) := by
    apply Record.keepSlice src.data
    intro l start last
    rw [size] at last
    exact frame l (by simp; omega)
  obtain ⟨t,go,regs,dst,out,rest⟩ := Record.Projection.project_spec (s := d) projection
    (entry row col) v (fun _ => rfl) j.isLt atCol valid (p := q) (q := p+1) rfl
    ((keep 6 (by decide)).trans src.stop) cur ((keep 1 (by decide)).trans src.one)
    ((keep 7 (by decide)).trans src.stride) rfl fit (by omega) (by omega) input
  have final (i : Reg) (h : i ∉ [4,5,8,9]) : t.regs i = s.regs i := by
    simp at h
    exact (regs i (by simp [projection,h])).trans (by simp [d,Data.set,h,keep i h.1])
  refine ⟨t,(head.within.seq (cp.within.seq (idx.within.seq go))).mono (by simp; omega),
    ⟨⟨(final 1 (by decide)).trans src.one,(final 2 (by decide)).trans src.len⟩,
      (final 3 (by decide)).trans src.base,(final 6 (by decide)).trans src.stop,
      (final 7 (by decide)).trans src.stride,?_⟩,?_,outputsSlice_cons.mpr ⟨?_,out⟩,?_⟩
  · refine Record.keepSlice input ?_
    intro i l h
    rw [size] at h
    exact rest i (by omega)
  · rwa [show p+(xs.length+1) = p+1+xs.length by omega]
  · exact (rest p (by omega)).trans len.1
  exact fun i hi => (rest i (by omega)).trans (frame i (by simp; omega))

end MatrixAlgorithms.COO.Stream
