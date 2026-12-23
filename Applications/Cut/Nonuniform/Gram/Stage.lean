import Applications.Cut.Nonuniform.Gram.Residual

/-! A complete pivot step, including its stack movement, overwrites,
and the increment of the pivot index. No matrix entry is reevaluated. -/
namespace SC.GramRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n m w i p j k t l : ℕ} {s a b : Scores.State} {A : Fin n → Fin n → ℚ}
    {x : Fin n} {q : ℚ} {v : Fin n → ℚ}

def stage : Block :=
  .seq save <| .seq extract <| .seq reserve <| .seq push <|
    .seq reduce (.op (.alu .wordAdd 3 ![3,1]))

def stageCost (n k : ℕ) :=
  1+(n*(4+3+2)+2)+((8+price k)+(4+(1+(3*k*n*(7+3+2)+2)+(1+(n*n*(11+3+2)+2)+1))))

theorem stage_spec (h : Header s n x.val) (data : TableAt s w A) (ptr : s.regs 8 = .inl p)
    (used : s.regs 9 = .inl j) (fit : p < 2^w)
    (depth : Digits.depth (coeff A x) ≤ k)
    (space : floorPtr n k + (vec (coeff A x)).1*n ≤ p)
    (count : j+(vec (coeff A x)).1 < 2^w) :
    let m := (vec (coeff A x)).1
    ∃ a, ExecWithin w stage s a (stageCost n k) ∧
      Header a n (x.val+1) ∧ TableAt a w (residual A x) ∧ a.regs 8 = .inl (p-m*n) ∧
      a.regs 9 = .inl (j+m) ∧ ArrayAt a w (p-m*n) (block A x) ∧
      ∀ i, p ≤ i → a.mem i = s.mem i := by
  have bound : (vec (coeff A x)).1 ≤ 3*k := length_le _ depth
  have floor : floorPtr n k < 2^w := by omega
  have room : scratch n < 2^w := by unfold floorPtr at floor; omega
  have small : scratch n+(vec (coeff A x)).1 ≤ p-(vec (coeff A x)).1*n := by unfold floorPtr at space; omega
  have fits : p-(vec (coeff A x)).1*n+(vec (coeff A x)).1*n < 2^w := by omega
  obtain ⟨b,copy,l,r,c⟩ := save_spec h data room
  have hb := h.low l
  have db := r.array data (by unfold column; omega)
  obtain ⟨d,dig,q,last,digits,rest⟩ := extract_spec hb c depth floor
  have hd := frozen dig (by decide) hb
  have cd := rest.array c (by unfold scratch; omega)
  have dd := rest.array db (by unfold scratch column; omega)
  have pd := (Frame.saved dig 8 (by decide)).trans ((l 8 (by decide)).trans ptr)
  have jd := (Frame.saved dig 9 (by decide)).trans ((l 9 (by decide)).trans used)
  obtain ⟨e,alloc,pe,je,len,f⟩ := reserve_spec hd pd jd last digits.fit fit (by omega) count
  have he := frozen alloc.within (by decide) hd
  obtain ⟨g,put,lg,rg,out⟩ := push_spec he pe len (cd.keep f.mem_eq)
    (digits.keep f.mem_eq) small fits
  have hg := he.low lg
  have cg := rg.array (cd.keep f.mem_eq) (by unfold scratch at small; omega)
  have dg := rg.array (dd.keep f.mem_eq) (by unfold scratch column at small; omega)
  obtain ⟨u,update,lu,ru,res⟩ := reduce_spec hg dg cg
    ((lg 12 (by decide)).trans ((f.reg 12 (by decide)).trans q))
  have hu := hg.low lu
  have next := exec_wordAdd (w := w) (dst := 3) hu.idx hu.one
    (by unfold scratch at room; omega)
  have le : 1+((vec (coeff A x)).1*n*(7+3+2)+2) ≤ 1+(3*k*n*(7+3+2)+2) := by
    have := Nat.mul_le_mul_right n bound
    omega
  refine ⟨_,copy.within.seq (dig.seq (alloc.within.seq
      ((put.within.mono le).seq (update.seq next).within))),
    ⟨hu.zero,hu.one,hu.dim,rfl,hu.base,hu.len,hu.col,hu.buf⟩,res.keep rfl,
    (lu 8 (by decide)).trans ((lg 8 (by decide)).trans pe),
    (lu 9 (by decide)).trans ((lg 9 (by decide)).trans je),
    (ru.array out (by unfold scratch column at small; omega)).keep rfl,?_⟩
  intro i hi
  have cut : 3+n*n+n ≤ scratch n := le_rfl
  exact (ru i (by omega)).trans ((rg i (by omega)).trans
    ((congrFun f.mem_eq i).trans ((rest i (by omega)).trans (r i (by unfold column; omega)))))

end SC.GramRAM
