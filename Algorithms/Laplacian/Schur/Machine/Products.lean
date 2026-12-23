import Algorithms.Laplacian.Schur.Machine.Blend
import Algorithms.Matrix.RowMajor.MulVec

/-! Multiply a vector successively by the child inverse, the reduced
network and the child inverse again. Each product occupies the next
k cells. The first product remains live for the final correction. -/
noncomputable section
namespace GraphAlgorithms.Schur.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel
open scoped Matrix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {n k w p q r u : ℕ} {s t : D}

private structure Cursor (k q r : ℕ) (s : D) : Prop extends Bounds s (k*k) where
  input : s.regs 5 = .inl q
  out : s.regs 4 = .inl r
  cols : s.regs 12 = .inl k
  rows : s.regs 14 = .inl k

private def multiply (src : Reg) : Block :=
  .seq (.op (.copy 6 src)) <| .seq (.op (.copy 13 4)) <|
  .seq (zeroScatter Dense.contribution) <|
  .seq (.op (.copy 5 4)) (.op (.copy 4 13))

private def multiplyTime (k : ℕ) := 1+(1+((4*k+k*k*14+7)+2))

private theorem multiply_spec {src : Reg} {M : Mat k} {x : Vec k} (ptr : Cursor k q r s)
    (base : s.regs src = .inl p) (mat : Holds s p (Dense.flat M)) (vec : Holds s q x)
    (sep : p+k*k ≤ r) (safe : q+k ≤ r) (room : r+k < 2^w) :
    ∃ t, Exec w (multiply src) s t (multiplyTime k) ∧ Cursor k r (r+k) t ∧
      Holds t r (M *ᵥ x) ∧ Outside s t r k ∧ t.regs 19 = s.regs 19 ∧
      t.regs 20 = s.regs 20 := by
  let d := (s.set 6 (.inl p)).set 13 (.inl r)
  have args : Dense.RowArgs d p q r k k :=
    ⟨⟨ptr.one,ptr.len⟩,ptr.out,ptr.input,rfl,ptr.cols,rfl,ptr.rows⟩
  obtain ⟨e,run,_,out,next,f⟩ := Dense.apply_spec args mat vec sep safe room
  have dest := (f.reg 4 (by simp)).trans ptr.out
  have step := exec_copy (dst := 5) dest (by omega : r < 2^w)
  have last := exec_copy (s := e.set 5 (.inl r)) (dst := 4) (a := 13) (n := r+k) next room
  unfold multiply
  refine ⟨_,thenDo (1+((4*k+k*k*14+7)+2)) (exec_copy base (by omega)) <|
    thenDo ((4*k+k*k*14+7)+2) (exec_copy (n := r) (by exact ptr.out) (by omega))
      (run.seq (step.seq last)),⟨⟨?_,?_⟩,rfl,rfl,?_,?_⟩,out,
      fun j hj => f.mem j (by simp; omega),f.reg 19 (by simp),f.reg 20 (by simp)⟩
  · exact (f.reg 1 (by simp)).trans ptr.one
  · exact (f.reg 2 (by simp)).trans ptr.len
  · exact (f.reg 12 (by simp)).trans ptr.cols
  exact (f.reg 14 (by simp)).trans ptr.rows

private def productsStart : Block :=
  .seq (.op (.const 12 (.word 2))) <| .seq (.op (.alu .wordDiv 12 ![18,12])) <|
  .seq (.op (.copy 14 12)) <| .seq (.op (.alu .wordMul 2 ![12,12])) <|
  .seq (.op (.copy 5 22)) (.op (.alu .wordAdd 4 ![22,18]))

private theorem productsStart_spec (one : s.regs 1 = .inl 1) (dest : s.regs 22 = .inl r)
    (dim : s.regs 18 = .inl n) (many : 2 ≤ n) (small : n/2*(n/2) ≤ r)
    (room : r+n < 2^w) :
    ∃ t, Exec w productsStart s t 6 ∧ Cursor (n/2) r (r+n) t ∧
      t.regs 19 = s.regs 19 ∧ t.regs 20 = s.regs 20 ∧ t.mem = s.mem := by
  unfold productsStart
  exact ⟨_,thenDo 5 (exec_word (by omega : 2 < 2^w)) <|
    thenDo 4 (exec_wordDiv (i := n) (j := 2) (by exact dim) rfl (by omega) (by omega) (by decide)) <|
    thenDo 3 (exec_copy (n := n/2) rfl (by omega)) <|
    thenDo 2 (exec_wordMul (i := n/2) (j := n/2) rfl rfl (by omega) (by omega) (by omega)) <|
    thenDo 1 (exec_copy (n := r) (by exact dest) (by omega))
      (exec_wordAdd (u := r) (v := n) (by exact dest) (by exact dim) room),
    ⟨⟨one,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

def products : Block :=
  .seq productsStart <| .seq (multiply 20) <| .seq (multiply 19) (multiply 20)

def productsTime (k : ℕ) := 6+(multiplyTime k+(multiplyTime k+multiplyTime k))

theorem products_spec (one : s.regs 1 = .inl 1) (dest : s.regs 22 = .inl r)
    (dim : s.regs 18 = .inl n) (many : 2 ≤ n)
    (system : s.regs 19 = .inl p) (inverse : s.regs 20 = .inl q)
    {S C : Mat (n/2)} (mat : Holds s p (Dense.flat S)) (pre : Holds s q (Dense.flat C))
    {x : Vec (n/2)} (vec : Holds s r x)
    (sep : p+n/2*(n/2) ≤ r) (safe : q+n/2*(n/2) ≤ r) (room : tempEnd r n (n/2) < 2^w) :
    ∃ t, Exec w products s t (productsTime (n/2)) ∧ t.regs 12 = .inl (n/2) ∧
      Holds t (r+n) (C *ᵥ x) ∧ Holds t (r+n+n/2+n/2) (C *ᵥ (S *ᵥ (C *ᵥ x))) ∧
      (∀ j, j < r+n ∨ tempEnd r n (n/2) ≤ j → t.mem j = s.mem j) := by
  unfold tempEnd at room
  obtain ⟨d,init,h,a,b,mem⟩ := productsStart_spec one dest dim many (by omega)
    (by omega : r+n < 2^w)
  obtain ⟨e,fst,h',y,f,sys,inv⟩ := multiply_spec (M := C) (x := x) h (b.trans inverse)
    (fun i => (congrFun mem _).trans (pre i)) (fun i => (congrFun mem _).trans (vec i))
    (by omega) (by omega) (by omega : r+n+n/2 < 2^w)
  obtain ⟨l,snd,h'',z,g,_,inv'⟩ := multiply_spec (M := S) h' (sys.trans (a.trans system))
    (fun i => (f _ (by omega)).trans ((congrFun mem _).trans (mat i))) y
    (by omega) le_rfl (by omega : r+n+n/2+n/2 < 2^w)
  obtain ⟨t,third,h₃,v,u,_⟩ := multiply_spec (M := C) h'' (inv'.trans (inv.trans (b.trans inverse)))
    (fun i => (g _ (by omega)).trans ((f _ (by omega)).trans ((congrFun mem _).trans (pre i)))) z
    (by omega) le_rfl room
  refine ⟨_,init.seq (fst.seq (snd.seq third)),h₃.cols,?_,v,?_⟩
  · exact fun i => (u _ (by omega)).trans ((g _ (by omega)).trans (y i))
  intro j hj
  unfold tempEnd at hj
  exact (u _ (by omega)).trans ((g _ (by omega)).trans
    ((f _ (by omega)).trans (congrFun mem _)))

/-- Apply the block diagonal part of the lifted operator, retaining
the transformed pivot entries and the two child matrices. -/
def diagonalPart : Block := .seq products blend
def diagonalTime (n : ℕ) := productsTime (n/2) + (6+(1+(n*17+2)))

variable {A : Mat n}

theorem diagonalPart_spec (one : s.regs 1 = .inl 1) (dest : s.regs 22 = .inl r)
    (dim : s.regs 18 = .inl n) (many : 2 ≤ n)
    (system : s.regs 19 = .inl (child p n)) (inverse : s.regs 20 = .inl (childEnd p n))
    (src : s.regs 21 = .inl p)
    (mat : Holds s (child p n) (Dense.flat (smaller A)))
    (pre : Holds s (childEnd p n) (Dense.flat (Halving.dense (smaller A))))
    (data : Holds s p (Dense.flat (build A (Halving.order n)).mat))
    {x : Vec n} (vec : Holds s r x)
    (safe : childEnd p n+n/2*(n/2) ≤ r) (room : tempEnd r n (n/2) < 2^w) :
    ∃ t, ExecWithin w diagonalPart s t (diagonalTime n) ∧
      Holds t r (Partial.scatter A (Halving.order n) (Halving.keep n) x
        (Halving.correction (smaller A) (Halving.dense (smaller A))
          (Partial.gather (Halving.order n) (Halving.keep n) x))) ∧
      (∀ j, j < r ∨ tempEnd r n (n/2) ≤ j → t.mem j = s.mem j) := by
  have sub : Holds s r (Partial.gather (Halving.order n) (Halving.keep n) x) :=
    fun i => vec (Halving.keep n i).val
  have endEq : child p n + n/2*(n/2) = childEnd p n := rfl
  have base : p+n*n ≤ child p n := by unfold child limit vals cols rows finish column tmp; omega
  obtain ⟨d,run,len,first,last,f⟩ := products_spec one dest dim many system inverse
    mat pre sub (by omega) safe room
  obtain ⟨t,step,out,g⟩ := blend_spec (A := A) (x := x)
    ((Frame.saved run.within 1 (by decide)).trans one)
    ((Frame.saved run.within 22 (by decide)).trans dest)
    ((Frame.saved run.within 18 (by decide)).trans dim) len
    ((Frame.saved run.within 21 (by decide)).trans src)
    (fun i => (f _ (by omega)).trans (vec i)) first last
    (fun i => (f _ (by omega)).trans (data i)) (by omega) room (by omega)
  refine ⟨_,run.within.seq step,out,fun j hj => (g j ?_).trans (f j (by omega))⟩
  unfold tempEnd at hj
  omega

end GraphAlgorithms.Schur.Machine
