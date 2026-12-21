import NonuniformCut.GramHeader

/-! Return the transpose of the factor as an ordinary rectangular table.
The row count, vertex count and flat length precede the entries. -/
namespace SC.GramRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q ArrayAt Block)
open MatrixAlgorithms.Dense

variable {n m w i p j k t l : ℕ} {s a b : Scores.State} {A : Fin n → Fin n → ℚ}
    {x : Fin n} {q : ℚ} {v : Fin n → ℚ}

def table (F : Factor n) : Table ℚ := ⟨F.1,n,Matrix.of fun i y => F.2 y i⟩

def prepend (src : Fin 28) : Block :=
  .seq (.op (.alu .wordSub 8 ![8,1])) (.op (.store 8 src))

theorem prepend_spec {src : Fin 28} (safe : src ≠ 8) (ptr : s.regs 8 = .inl (p+1))
    (one : s.regs 1 = .inl 1) (val : s.regs src = .inl m) (fit : p+1 < 2^w) (size : m < 2^w) :
    Exec w (prepend src) s ((s.set 8 (.inl p)).write p (.inl m)) 2 := by
  have move := exec_wordSub (dst := 8) ptr one fit (by omega)
  rw [Nat.add_sub_cancel] at move
  have put := Exec.store (k := w) (x := s.set 8 (.inl p)) (addr := 8) (src := src) (a := p)
    (by simp [address,Data.set,show p < 2^w by omega])
    (by simp [admissible,Data.set,safe,val,size])
  rw [show (s.set 8 (.inl p)).regs src = .inl m by simp [Data.set,safe,val]] at put
  exact move.seq put

def finish : Block :=
  .seq (.op (.alu .wordMul 10 ![9,2])) <| .seq (prepend 10) <|
    .seq (prepend 2) (prepend 9)

theorem finish_spec {F : Factor n} (h : Header s n n)
    (ptr : s.regs 8 = .inl p) (dim : s.regs 9 = .inl F.1)
    (out : Stack s p F) (room : p+F.1*n < 2^w)
    (valid : 3 ≤ p) (fn : n < 2^w) (fm : F.1 < 2^w) :
    ∃ a, Exec w finish s a 7 ∧ slice 8 (tableEnc ℚ) w (table F) a := by
  obtain ⟨q,rfl⟩ : ∃ q, p = q+1+1+1 := ⟨p-3,by omega⟩
  have size : F.1*n < 2^w := by omega
  have mul := exec_wordMul (dst := 10) dim h.dim fm fn size
  let b := s.set 10 (.inl (F.1*n))
  have len := prepend_spec (src := 10) (s := b) (p := q+1+1) (by decide) ptr h.one rfl
    (by omega) size
  let c := (b.set 8 (.inl (q+1+1))).write (q+1+1) (.inl (F.1*n))
  have cols := prepend_spec (src := 2) (s := c) (p := q+1) (by decide) rfl h.one h.dim
    (by omega) fn
  let d := (c.set 8 (.inl (q+1))).write (q+1) (.inl n)
  have rows := prepend_spec (src := 9) (s := d) (p := q) (by decide) rfl h.one dim
    (by omega) fm
  refine ⟨_,mul.seq (len.seq (cols.seq rows)),q,rfl,by omega,?_,?_,?_⟩
  all_goals
    simp only [table,tableEnc,ValueEncoding.comap,encProd_encode,encWord_encode,
      List.singleton_append,vectorCells]
  · simp only [List.length_cons,List.length_ofFn]
    omega
  · rw [outputsSlice_cons,outputsSlice_cons,outputsSlice_cons]
    refine ⟨by simp [Data.write],by simp [Data.write,d,c,Data.set],
      by simp [Data.write,d,c,Data.set,show q+1+1 ≠ q by omega],?_⟩
    intro i hi
    rw [List.length_ofFn] at hi
    let u : Fin (F.1*n) := ⟨i,hi⟩
    have eq : u.modNat.val+n*u.divNat.val = i := congrArg Fin.val
      (finProdFinEquiv.apply_symm_apply u)
    have e := out u.divNat u.modNat
    rw [eq] at e
    simp [Data.write,d,c,b,Data.set,show q+1+1+1+i ≠ q by omega,
      show q+1+1+1+i ≠ q+1 by omega,show q+1+1+1+i ≠ q+1+1 by omega]
    exact e
  · intro v hv
    simp only [List.mem_cons,List.mem_ofFn] at hv
    rcases hv with rfl|rfl|rfl|⟨i,rfl⟩
    · exact decide_eq_true fm
    · exact decide_eq_true fn
    · exact decide_eq_true size
    · rfl

end SC.GramRAM
