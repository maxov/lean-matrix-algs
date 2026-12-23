import Applications.Discrepancy.Gaussian.Determinant.Loop

/-! A Gaussian-rational input has one dimension word and the
length-prefixed row-major arrays of real and imaginary parts. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k lo hi : ℕ} {s a t : X}
    {x y z : G} {A : Table n} {B : Table (n+1)} {c : Fin (n+1)}

structure Request where
  n : ℕ
  A : Table n

def input : ValueEncoding Q Request :=
  (encProd encWord (encProd Rational.vector Rational.vector)).comap (fun a =>
    (a.n,List.ofFn (flat (a.A.map Prod.fst)),List.ofFn (flat (a.A.map Prod.snd)))) (by
      rintro ⟨n,A⟩ ⟨m,B⟩ h
      obtain ⟨rfl,h⟩ := Prod.mk.inj h
      obtain ⟨u,v⟩ := Prod.mk.inj h
      have re := flat_injective (List.ofFn_injective u)
      have im := flat_injective (List.ofFn_injective v)
      have eq : A = B := Matrix.ext fun i j =>
        Prod.ext (congrArg (fun M => M i j) re) (congrArg (fun M => M i j) im)
      cases eq
      rfl)

def imag (n : ℕ) := 2+n*n+1
def work (n : ℕ) := imag n+n*n
def second (n : ℕ) := work n+n*n
def last (n : ℕ) := second n+n*n

theorem layout (h : last n < 2^w) : Space w 2 (last n) 2 (imag n) (work n) (second n) n := by
  unfold last second work imag at *
  exact ⟨le_rfl,by omega,by omega,by omega,le_rfl,le_rfl,Or.inl le_rfl,h,by omega⟩

theorem data (cells : OutputsSlice s.mem 0 (input.encode ⟨n,A⟩)) (fit : work n < 2^w) :
    s.mem 0 = .inl n ∧ Stored s w 2 (imag n) A := by
  change OutputsSlice s.mem 0 (.inl n :: (Rational.vector.encode (List.ofFn (flat (A.map Prod.fst))) ++
    Rational.vector.encode (List.ofFn (flat (A.map Prod.snd))))) at cells
  rw [outputsSlice_cons] at cells
  obtain ⟨x,y⟩ := splitCells cells.2
  rw [vectorSlice] at x
  rw [vectorCells,List.length_cons,List.length_ofFn,vectorSlice] at y
  refine ⟨cells.1,⟨?_,x.2⟩,fit,?_⟩
  · unfold work imag at fit; omega
  · rw [show imag n = 0+1+(n*n+1)+1 by unfold imag; omega]
    exact y.2

def setup : Prog :=
  .seq (.op (.load 2 0)) <| .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.const 4 (.word 2))) <| .seq (.op (.alu .wordMul 3 ![2,2])) <|
  .seq (.op (.alu .wordAdd 5 ![4,3])) <| .seq (.op (.alu .wordAdd 5 ![5,1])) <|
  .seq (.op (.alu .wordAdd 6 ![5,3])) (.op (.alu .wordAdd 7 ![6,3]))

theorem setup_spec (zero : s.regs 0 = .inl 0) (cells : OutputsSlice s.mem 0 (input.encode ⟨n,A⟩))
    (fit : last n < 2^w) :
    ∃ t, Exec w setup s t 8 ∧ Args t 2 (imag n) (work n) (second n) n ∧
      Stored t w 2 (imag n) A := by
  have h := layout fit
  have room : work n < 2^w := by unfold last second at fit; omega
  obtain ⟨head,mat⟩ := data cells room
  unfold last second work imag at fit
  refine ⟨_,thenDo 7 (exec_read zero head (Nat.two_pow_pos w) (decide_eq_true h.dim)) <|
    thenDo 6 (exec_word h.one) <| thenDo 5 (exec_word (by omega : 2 < 2^w)) <|
    thenDo 4 (exec_wordMul (i := n) (j := n) rfl rfl h.dim h.dim h.square) <|
    thenDo 3 (exec_wordAdd (u := 2) (v := n*n) rfl rfl (by omega)) <|
    thenDo 2 (exec_wordAdd (u := 2+n*n) (v := 1) rfl rfl (by omega)) <|
    thenDo 1 (exec_wordAdd (u := imag n) (v := n*n) rfl rfl room)
      (exec_wordAdd (u := work n) (v := n*n) rfl rfl (by unfold work imag; omega)),
    ⟨zero,rfl,rfl,rfl,rfl,rfl,rfl⟩,mat.keep rfl⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM
