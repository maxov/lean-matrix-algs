import Algorithms.Matrix.Elimination.Inverse
import Algorithms.Matrix.RowMajor.MulVec

namespace MatrixAlgorithms.Elimination
open MatrixAlgorithms.Dense Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n w q p : ℕ} {s d t : D} {A X : Mat n n} {v : Vec n} {k : Fin n}

variable {r : ℕ} {x : Vec n}

/-- Repeated queries can use the same inverse and the same temporary column.
The pointer to the new right-hand side is supplied in register 15. -/
def locate (stride : Reg) : Block :=
  .seq (storeAt 14 16 6 stride) <| .seq (.op (.alu .wordAdd 4 ![16,1])) <|
  .seq (.op (.copy 13 4)) <| .seq (.op (.copy 12 14)) (.op (.copy 5 15))

def queryAt (stride : Reg) : Block := .seq (locate stride) (zeroScatter contribution)

def query := queryAt 2

def queryTime (n : ℕ) := 14*n^2+4*n+13

structure Solution (x : Vec n) (p : ℕ) (t : D) : Prop where
  ret : t.regs 16 = .inl p
  len : t.mem p = .inl n
  data : Holds t (p+1) x

theorem Solution.answer (h : Solution x p t) (room : p+1+n < 2^w) :
    slice 16 vectorEnc w (List.ofFn x) t :=
  vector_result h.ret (by omega) h.len h.data

theorem query_spec {stride : Reg} {z : ℕ} (offset : s.regs stride = .inl z) (hz : n*n ≤ z)
    (head : Bounds s (n*n)) (mat : s.regs 6 = .inl p)
    (dim : s.regs 14 = .inl n) (vec : s.regs 15 = .inl r)
    (input : Holds s p (flat A)) (rhs : Holds s r x)
    (sep : r+n ≤ p+z) (room : p+z+1+n < 2^w) :
    ∃ t, Exec w (queryAt stride) s t (queryTime n) ∧ Solution (A *ᵥ x) (p+z) t ∧
      Outside s t (p+z) (1+n) := by
  have fit : n < 2^w := by omega
  let u := p+z+1
  have start : ∃ d, Exec w (locate stride) s d 6 ∧ RowArgs d p r u n n ∧
      d.regs 16 = .inl (p+z) ∧ d.mem (p+z) = .inl n ∧
      Outside s d (p+z) 1 := by
    unfold locate
    refine ⟨_,thenDo 4 (exec_storeWordAt mat offset (by omega) (by decide) dim fit) <|
      thenDo 3 (exec_wordAdd (u := p+z) (v := 1) rfl (by exact head.one) (by omega)) <|
      thenDo 2 (exec_copy (n := u) rfl (by unfold u; omega)) <|
      thenDo 1 (exec_copy (by exact dim) fit) (exec_copy (by exact vec) (by omega : r < 2^w)),
      ⟨⟨head.one,head.len⟩,rfl,rfl,mat,rfl,rfl,dim⟩,rfl,?_,?_⟩
    · simp [Data.set,Data.write]
    · intro i hi
      simp [Data.set,Data.write,Function.update_of_ne (show i ≠ p+z by omega)]
  obtain ⟨d,init,args,ptr,len,frame⟩ := start
  unfold u at args
  obtain ⟨t,run,_,out,_,rest⟩ := Dense.apply_spec args (A := A) (x := x)
    (fun i => (frame _ (by omega)).trans (input i))
    (fun i => (frame _ (by omega)).trans (rhs i)) (by omega) (by omega) room
  rw [show queryTime n = 6+(4*n+n*n*14+7) by unfold queryTime; ring]
  refine ⟨_,init.seq run,⟨(rest.reg 16 (by decide)).trans ptr,
    (rest.mem _ (by simp)).trans len,out⟩,?_⟩
  intro i hi
  exact (rest.mem _ (by simp; omega)).trans (frame _ (by omega))

def solve : Block := .seq inverse query
def solveTime (n : ℕ) := invTime n + queryTime n

theorem solve_eq (sp : Space w n q p) (room : colBase p n+1+n < 2^w)
    (h : Input n q p s) (vec : s.regs 15 = .inl r) (sep : r+n ≤ p)
    (input : Holds s q (flat A)) (rhs : Holds s r x) :
    ∃ t, Exec w solve s t (solveTime n) ∧ Solution (A⁻¹ *ᵥ x) (colBase p n) t ∧
      Holds t p (flat A⁻¹) ∧ Outside s t p (scratch n+1) := by
  obtain ⟨d,run,out,frame⟩ := inverse_spec sp h input
  have off : colBase p n = p+n*n := rfl
  obtain ⟨t,mul,ans,rest⟩ := query_spec out.len le_rfl out.toBounds out.inv out.dim
    ((Frame.saved run.within 15 (by decide)).trans vec) out.data (x := x)
    (fun i => (frame _ (by omega)).trans (rhs i)) (by omega) room
  refine ⟨_,run.seq mul,ans,fun i => (rest _ (by omega)).trans (out.data i),?_⟩
  intro i hi
  unfold scratch at hi
  exact (rest _ (by omega)).trans (frame _ (by unfold scratch; omega))

theorem solve_spec (inv : IsUnit A.det) (sp : Space w n q p) (room : colBase p n+1+n < 2^w)
    (h : Input n q p s) (vec : s.regs 15 = .inl r) (sep : r+n ≤ p)
    (input : Holds s q (flat A)) (rhs : Holds s r x) :
    ∃ t y, Exec w solve s t (solveTime n) ∧ Solution y (colBase p n) t ∧ A *ᵥ y = x ∧
      Holds t p (flat A⁻¹) ∧ Outside s t p (scratch n+1) := by
  obtain ⟨t,run,out,keep⟩ := solve_eq sp room h vec sep input rhs
  exact ⟨_,_,run,out,by rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv A inv,Matrix.one_mulVec],keep⟩

end
end MatrixAlgorithms.Elimination
