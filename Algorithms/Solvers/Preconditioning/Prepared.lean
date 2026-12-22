import Algorithms.Solvers.Preconditioning.Loop
import Algorithms.Matrix.RowMajor.Output

/-! Repeated solves from prepared operator arrays. Allocate a zero iterate
at the caller's output pointer and use unit steps. The operator arrays
and the right-hand side stay in place, including when the count is zero. -/
namespace MatrixAlgorithms.Preconditioned
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel Operator
noncomputable section

variable {F G : Shape} {A : Family F} {B : Family G} {z : Input F G}
    {w p q r u : ℕ} {s : D}

structure Prepared (A : Family F) (B : Family G) (z : Input F G)
    (w p q r u : ℕ) (s : D) : Prop extends Header s z.n where
  count : s.regs 16 = .inl z.k
  mat : s.regs 18 = .inl p
  precond : s.regs 19 = .inl q
  rhs : s.regs 20 = .inl r
  out : s.regs 21 = .inl u
  right : Holds s r z.b
  data : OutputsSlice s.mem p (A.cells z.a)
  aux : OutputsSlice s.mem q (B.cells z.d)
  left : p+(A.cells z.a).length ≤ u
  middle : q+(B.cells z.d).length ≤ u
  last : r+z.n ≤ u
  room : u+1+z.n+z.n+z.n < 2^w
  fits : z.k < 2^w

def startZero : Block := .seq (.op (.copy 4 21)) <| .seq (Dense.putWord 14) <|
  .seq (.op (.copy 21 4)) <| .seq (.op (.const 8 (.rational 0))) <|
  .seq (alloc 4 14 11 1 8) <| .seq (.op (.copy 22 4)) <|
  .seq (.op (.alu .wordAdd 23 ![22,14])) <| .seq (.op (.const 15 (.rational 1)))
    (.op (.const 17 (.word 0)))

theorem startZero_spec (h : Prepared A B z w p q r u s) (unit : z.rate = 1) :
    ∃ t, Exec w startZero s t (4*z.n+12) ∧
      live A B z (trailing z.n p q r u) 0 w 0 t ∧ Outside s t u (z.n+1) := by
  have fit := h.room
  have init := exec_copy (dst := 4) h.out (by omega : u < 2^w)
  have header := Dense.put_spec (s := s.set 4 (.inl u)) (src := 14) (v := z.n)
    (p := u) rfl h.one h.rows (by omega : z.n < 2^w) (by omega)
  let d := ((s.set 4 (.inl u)).write u (.inl z.n)).set 4 (.inl (u+1))
  have set := exec_copy (s := d) (dst := 21) (a := 4) (n := u+1) rfl (by omega : u+1 < 2^w)
  have zero := exec_zero (s := d.set 21 (.inl (u+1))) (dst := 8) (w := w)
  let e := (d.set 21 (.inl (u+1))).set 8 (.inr 0)
  obtain ⟨f,fill,_,endPtr,_,arr,fr⟩ := alloc_spec (s := e) (ptr := 4) (len := 14)
    (limit := 11) (one := 1) (value := 8) (v := .inr 0) (base := u+1) (n := z.n)
    rfl h.rows h.one rfl (by omega : u+1+z.n < 2^w) rfl (by decide) (by decide) (by decide)
  have img := exec_copy (dst := 22) endPtr (by omega : u+1+z.n < 2^w)
  have dim := (fr.reg 14 (by decide)).trans h.rows
  have corr := exec_wordAdd (x := f.set 22 (.inl (u+1+z.n))) (a := 22) (b := 14) (dst := 23)
    (u := u+1+z.n) (v := z.n) rfl dim (by omega : u+1+z.n+z.n < 2^w)
  have rest (j : ℕ) (hj : j < u ∨ u+(z.n+1) ≤ j) : f.mem j = s.mem j := by
    rw [fr.mem _ (by simp; omega)]
    simp [d,e,Data.set,Data.write,show j ≠ u by omega]
  rw [show 4*z.n+12 = 1+(2+(1+(1+((4*z.n+3)+(1+(1+(1+1))))))) by omega]
  unfold startZero
  have lo := h.left
  have mid := h.middle
  have hi := h.last
  refine ⟨_,init.seq (header.seq (set.seq (zero.seq (fill.seq (img.seq
    (corr.seq (exec_one.seq (exec_word (Nat.two_pow_pos w))))))))),
    ⟨⟨⟨⟨(fr.reg 0 (by decide)).trans h.zero,(fr.reg 1 (by decide)).trans h.one,dim⟩,
    by rw [unit]; rfl,(fr.reg 16 (by decide)).trans h.count,rfl,(fr.reg 18 (by decide)).trans h.mat,
    (fr.reg 19 (by decide)).trans h.precond,(fr.reg 20 (by decide)).trans h.rhs,
    (fr.reg 21 (by decide)).trans rfl,rfl,rfl,rfl⟩,?_,
    fun i => (rest (r+i.val) (by omega)).trans (h.right i),
    keepSlice h.data (fun i hj => rest (p+i) (by omega)),
    keepSlice h.aux (fun i hj => rest (q+i) (by omega)),
    fit,h.fits,trailing_separated A B z lo mid hi,?_,?_⟩,fun i => arr i i.isLt⟩,rest⟩
  · change f.mem u = _
    rw [fr.mem _ (by simp)]
    simp [d,e,Data.set,Data.write]
  · change Live 21 ∧ (21 : Reg) ≠ 17; decide
  · change Live 22 ∧ (22 : Reg) ≠ 17; decide

def fromZero (A : Family F) (B : Family G) : Block :=
  .seq startZero (.seq (loop A B 21 22) (.op (.alu .wordSub 17 ![21,1])))

theorem fromZero_spec (h : Prepared A B z w p q r u s) (unit : z.rate = 1) (zero : z.x = 0) :
    ∃ t, ExecWithin w (fromZero A B) s t (fees A B z+4*z.n+15) ∧
      t.regs 17 = .inl u ∧ Holds t (u+1) (iterate A B z z.k) ∧ t.mem u = .inl z.n ∧
      Outside s t u (1+z.n+z.n+z.n) := by
  obtain ⟨d,start,ok,mem⟩ := startZero_spec h unit
  rw [← zero] at ok
  obtain ⟨t,run,⟨last,result⟩,_,fr⟩ := loop_spec A B z _ ok
  have fit := h.room
  have ret := exec_wordSub (a := 21) (dst := 17) (i := u+1) last.cur last.one
    (by omega : u+1 < 2^w) (by omega)
  refine ⟨_,(start.within.seq (run.seq ret.within)).mono (by omega),?_,result,last.len,?_⟩
  · simp [Data.set]
  · intro i hi
    exact (fr.mem i (by simp [writable,trailing]; omega)).trans (mem i (by omega))

end
end MatrixAlgorithms.Preconditioned
