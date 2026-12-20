import MatrixAlgorithms.Copy
import MatrixAlgorithms.SparseInput
import MatrixAlgorithms.DenseInput

/-! Materialize a transpose in fresh memory. Three equal-sized blocks
include their length words. Copy the columns, rows and weights in order,
then exchange the dimensions. The original table remains readable. -/
namespace MatrixAlgorithms.COO
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

def transpose (a : Table) : Table := ⟨a.n,a.m,a.z,a.A.swap⟩

theorem transpose_matrix (a : Table) : (transpose a).A.matrix = a.A.matrix.transpose :=
  a.A.matrix_swap

namespace Transpose

variable {w n p q : ℕ} {s t : D} {src : Reg} {l : Cells}

def advance (src : Reg) : Block :=
  .seq (Kernel.copy src) (.op (.alu .wordAdd 4 ![4,2]))

def Saved (s t : D) := ∀ i, Protected i → i ≠ 4 → t.regs i = s.regs i

theorem advance_spec (head : Bounds s n) (dest : s.regs 4 = .inl p)
    (source : s.regs src = .inl q) (live : Protected src)
    (hp : p+n < 2^w) (safe : q+n ≤ p)
    (len : l.length = n) (cells : OutputsSlice s.mem q l)
    (valid : ∀ v ∈ l, admissible w v = true) :
    ∃ t, ExecWithin w (advance src) s t (7*n+4) ∧
      OutputsSlice t.mem p l ∧ Bounds t n ∧ t.regs 4 = .inl (p+n) ∧
      Saved s t ∧ Outside s t p n := by
  obtain ⟨d, run, data, keep, rest⟩ := copySlice head dest source live (by omega)
    hp.le (by omega) (Or.inl safe) len cells valid
  have more := exec_wordAdd (dst := 4) ((keep 4 (by decide)).trans dest)
    ((keep 2 (by decide)).trans head.len) hp
  refine ⟨_, (run.seq more.within).mono (by omega), data,
    ⟨(keep 1 (by decide)).trans head.one, (keep 2 (by decide)).trans head.len⟩,
    rfl, ?_, rest⟩
  exact fun i hi ne => (Function.update_of_ne ne _ _).trans (keep i hi)

/-- Registers 5, 6, 7, 12 mark the input blocks and the two dimensions.
Register 13 retains the output base as the cursor in 4 advances. -/
def beginCopy : Block :=
  .seq Vector.header <| .seq (.op (.alu .wordAdd 2 ![5,0])) <|
  .seq (.op (.alu .wordAdd 6 ![2,2])) <| .seq (.op (.alu .wordAdd 7 ![6,2])) <|
  .seq (.op (.alu .wordAdd 12 ![7,1])) <| .seq (.op (.alu .wordAdd 4 ![12,1]))
  (.op (.alu .wordAdd 13 ![4,0]))

def endInput (n : ℕ) := n+n+n+2

structure Layout (s : D) (n : ℕ) : Prop extends Bounds s n where
  zero : s.regs 0 = .inl 0
  dst : s.regs 4 = .inl (endInput n)
  col : s.regs 5 = .inl n
  weight : s.regs 6 = .inl (n+n)
  rows : s.regs 7 = .inl (n+n+n)
  cols : s.regs 12 = .inl (n+n+n+1)
  ret : s.regs 13 = .inl (endInput n)

theorem begin_spec {z : ℕ} (zero : s.regs 0 = .inl 0) (num : s.mem 0 = .inl z)
    (fit : endInput (z+1) < 2^w) :
    ∃ t, Exec w beginCopy s t 10 ∧ Layout t (z+1) ∧ t.mem = s.mem := by
  let b := z+1
  have h := Vector.header_spec zero num (by unfold endInput at fit; omega : z+1 < 2^w)
  unfold beginCopy
  refine ⟨_, thenDo 6 h <| thenDo 5 (exec_wordAdd (u := b) (v := 0) ?_ ?_ ?_) <|
    thenDo 4 (exec_wordAdd (u := b) (v := b) ?_ ?_ ?_) <|
    thenDo 3 (exec_wordAdd (u := b+b) (v := b) ?_ ?_ ?_) <|
    thenDo 2 (exec_wordAdd (u := b+b+b) (v := 1) ?_ ?_ ?_) <|
    thenDo 1 (exec_wordAdd (u := b+b+b+1) (v := 1) ?_ ?_ fit)
      (exec_wordAdd (u := endInput b) (v := 0) ?_ ?_ fit), ?_, rfl⟩
  all_goals first | rfl | exact zero | exact ⟨⟨rfl,rfl⟩,zero,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    unfold endInput at fit; unfold b; omega

def dimensions : Block :=
  .seq (.op (.load 8 12)) <| .seq (.op (.load 9 7)) <|
  .seq (.op (.store 4 8)) <| .seq (.op (.alu .wordAdd 4 ![4,1])) (.op (.store 4 9))

theorem dimensions_spec {m r c : ℕ} (one : s.regs 1 = .inl 1)
    (dest : s.regs 4 = .inl p) (row : s.regs 7 = .inl r) (col : s.regs 12 = .inl c)
    (hm : s.mem r = .inl m) (hn : s.mem c = .inl n)
    (vm : admissible (K := ℝ) w (.inl m) = true) (vn : admissible (K := ℝ) w (.inl n) = true)
    (hr : r < 2^w) (hc : c < 2^w) (fit : p+1 < 2^w) :
    ∃ t, Exec w dimensions s t 5 ∧ OutputsSlice t.mem p [.inl n,.inl m] ∧
      t.regs 13 = s.regs 13 ∧ Outside s t p 2 := by
  let d := (s.set 8 (.inl n)).set 9 (.inl m)
  have a := exec_read (dst := 8) col hn hc vn
  have b := exec_read (s := s.set 8 (.inl n)) (dst := 9) (addr := 7)
    (by exact row : (s.set 8 (.inl n)).regs 7 = .inl r) hm hr vm
  have write := Exec.store (x := d) (k := w) (src := 8) (addr := 4) (a := p)
    (by change address w (s.regs 4) = _; simp [dest,address,show p < 2^w by omega]) vn
  let u := d.write p (.inl n)
  have inc := exec_wordAdd (x := u) (dst := 4) (a := 4) (b := 1)
    (u := p) (v := 1) (by exact dest) (by exact one) fit
  have last := Exec.store (x := u.set 4 (.inl (p+1))) (k := w) (src := 9) (addr := 4)
    (a := p+1) (by change address w (.inl (p+1) : ℕ ⊕ ℝ) = _; simp [address,fit]) vm
  refine ⟨(u.set 4 (.inl (p+1))).write (p+1) (.inl m),
    a.seq (b.seq (write.seq (inc.seq last))), ?_, rfl, ?_⟩
  · rw [outputsSlice_cons, outputsSlice_cons]
    simp [Data.write, Data.set, u, OutputsSlice]
  · intro i hi
    exact (Function.update_of_ne (by omega : i ≠ p+1) _ _).trans
      (Function.update_of_ne (by omega : i ≠ p) _ _)

def program : Block :=
  .seq beginCopy <| .seq (advance 5) <| .seq (advance 0) <| .seq (advance 6) dimensions

theorem cells (a : Table) : tableEnc.encode a =
    indexEnc.encode (indices a.A.row) ++ (indexEnc.encode (indices a.A.col) ++
      (vectorEnc.encode (List.ofFn a.A.value) ++ [.inl a.m,.inl a.n])) := by
  change (_ ++ (_ ++ _)) ++ _ = _
  simp only [List.append_assoc]
  rfl

theorem length (a : Table) : (tableEnc.encode a).length = endInput (a.z+1) := by
  rw [cells]
  rw [List.length_append, List.length_append, List.length_append, index_length, index_length,
    vector_length, List.length_cons, List.length_cons, List.length_nil]
  unfold endInput
  omega

theorem run {a : Table} (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 (tableEnc.encode a))
    (valid : ∀ v ∈ tableEnc.encode a, admissible w v = true)
    (fit : 2*endInput (a.z+1) ≤ 2^w) :
    ∃ t, ExecWithin w program s t (21*a.z+48) ∧
      slice 13 tableEnc w (transpose a) t ∧ Outside s t (endInput (a.z+1)) (endInput (a.z+1)) := by
  let b := a.z+1
  let base := endInput b
  have size : base = b+b+b+2 := rfl
  change 2*base ≤ 2^w at fit
  rw [cells] at stored valid
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq, or_imp, forall_and] at valid
  obtain ⟨vr, vc, vv, vm, vn⟩ := valid
  obtain ⟨rs, rest⟩ := MatrixAlgorithms.split stored
  rw [zero_add, index_length] at rest
  obtain ⟨cs, rest⟩ := MatrixAlgorithms.split rest
  rw [index_length] at rest
  obtain ⟨vs, dims⟩ := MatrixAlgorithms.split rest
  rw [vector_length, outputsSlice_cons, outputsSlice_cons] at dims
  obtain ⟨d, start, h, mem⟩ := begin_spec zero (index_slice.mp rs).1
    (by change base < 2^w; omega : endInput b < 2^w)
  obtain ⟨e, colRun, cols, he, pe, se, fe⟩ := advance_spec h.toBounds h.dst h.col (by decide)
    (by change base+b < 2^w; omega) (by change b+b ≤ base; omega) (index_length a.A.col)
    (keepSlice cs (fun _ _ => congrFun mem _)) vc
  obtain ⟨f, rowRun, rows, hf, pf, sf, ff⟩ := advance_spec he pe ((se 0 (by decide) (by decide)).trans
    h.zero) (by decide) (by change base+b+b < 2^w; omega) (by omega) (index_length a.A.row)
    (keepSlice rs (fun i hi => (fe _ (by rw [index_length] at hi; change i < b at hi
                                         change 0+i < base ∨ _; omega)).trans (congrFun mem _))) vr
  have before (i : ℕ) (hi : i < base) : f.mem i = s.mem i :=
    (ff _ (Or.inl (by change i < base+b; omega))).trans
      ((fe _ (Or.inl hi)).trans (congrFun mem _))
  obtain ⟨g, valRun, vals, hg, pg, sg, fg⟩ := advance_spec hf pf
    ((sf 6 (by decide) (by decide)).trans ((se 6 (by decide) (by decide)).trans h.weight))
    (by decide) (by change base+b+b+b < 2^w; omega) (by change b+b+b ≤ base+b+b; omega)
    (vector_length a.A.value) (keepSlice vs (fun i hi => before _ (by
      rw [vector_length] at hi; change i < b at hi; change b+b+i < base; omega))) vv
  have early (i : ℕ) (hi : i < base) : g.mem i = s.mem i :=
    (fg _ (Or.inl (by change i < base+b+b; omega))).trans (before _ hi)
  have saved : Saved d g := fun i hi ne => (sg _ hi ne).trans ((sf _ hi ne).trans (se _ hi ne))
  obtain ⟨u, finish, shape, ret, fu⟩ := dimensions_spec hg.one pg
    ((saved 7 (by decide) (by decide)).trans h.rows)
    ((saved 12 (by decide) (by decide)).trans h.cols)
    ((early _ (by change b+b+b < base; omega)).trans dims.1)
    ((early _ (by change b+b+b+1 < base; omega)).trans dims.2.1) vm vn
    (by change b+b+b < 2^w; omega) (by change b+b+b+1 < 2^w; omega)
    (by change base+b+b+b+1 < 2^w; omega)
  refine ⟨u, (start.within.seq (colRun.seq (rowRun.seq (valRun.seq finish.within)))).mono
    (by omega), ⟨base, ret.trans ((saved 13 (by decide) (by decide)).trans h.ret), by omega,
    by rw [length]; exact show base + base ≤ 2^w by omega, ?_, ?_⟩, ?_⟩
  · rw [cells]
    apply joinSlices
    · apply keepSlice cols
      intro i hi
      rw [index_length] at hi
      change i < b at hi
      exact (fu _ (Or.inl (show base+i < base+b+b+b by omega))).trans
        ((fg _ (Or.inl (show base+i < base+b+b by omega))).trans
          (ff _ (Or.inl (show base+i < base+b by omega))))
    rw [index_length]
    apply joinSlices
    · apply keepSlice rows
      intro i hi
      rw [index_length] at hi
      change i < b at hi
      exact (fu _ (Or.inl (show base+b+i < base+b+b+b by omega))).trans
        (fg _ (Or.inl (show base+b+i < base+b+b by omega)))
    rw [index_length]
    apply joinSlices
    · apply keepSlice vals
      intro i hi
      rw [vector_length] at hi
      change i < b at hi
      exact fu _ (Or.inl (show base+b+b+i < base+b+b+b by omega))
    rw [vector_length]
    exact shape
  · rw [cells]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, or_imp, forall_and]
    exact ⟨vc,vr,vv,vn,vm⟩
  · intro i hi
    change i < base ∨ base+base ≤ i at hi
    exact (fu _ (show i < base+b+b+b ∨ base+b+b+b+2 ≤ i by omega)).trans
      ((fg _ (show i < base+b+b ∨ base+b+b+b ≤ i by omega)).trans
        ((ff _ (show i < base+b ∨ base+b+b ≤ i by omega)).trans
          ((fe _ (show i < base ∨ base+b ≤ i by omega)).trans (congrFun mem _))))

end Transpose

theorem transpose_time : Realizes Transpose.program (withSpace tableEnc) (slice 13 tableEnc)
    transpose (fun a => 21*a.z+48)
    (fun s t => ∃ a, OutputsSlice s.mem 0 (tableEnc.encode a) ∧
      Outside s t (Transpose.endInput (a.z+1)) (Transpose.endInput (a.z+1))) := by
  rintro w a _ ⟨⟨_, fit, rfl⟩, space⟩
  rw [Transpose.length] at space
  have stored := initial_slice (tableEnc.encode a)
  obtain ⟨t, run, out, rest⟩ := Transpose.run (a := a) rfl stored fit.2
    (by omega : 2*Transpose.endInput (a.z+1) ≤ 2^w)
  exact ⟨t, run, out, a, stored, rest⟩

theorem transpose_work : RealComputableInO transpose (· + 1) Table.z := by
  apply transpose_time.work (k := 8) (c := 49) (by decide) (by decide) (by decide)
  · intro a w hw fit
    refine ⟨entry_init tableEnc Table.z a w hw fit, ?_⟩
    rw [Transpose.length]
    unfold Transpose.endInput
    have small := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a.z
    have big : 2 ^ (Nat.log 2 a.z + 1 + 4) ≤ 2 ^ w :=
      Nat.pow_le_pow_right (by decide) (by unfold Cslib.WordRAM.logWidth at hw; omega)
    rw [pow_add] at big
    omega
  · intro a; omega

end
end MatrixAlgorithms.COO
