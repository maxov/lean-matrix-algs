import Applications.Discrepancy.Projection.Matrix.Result

/-! Input is the weight vector followed by the original constraints.
Neither the rank nor the selected rows are supplied. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM
open MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p b w i j k : ℕ} {J : Matrix (Fin n) (Fin d) ℚ} {u : Fin n}
    {S : Finset (Fin n)} {s t a : X}
    {m q r : ℕ} {M : Matrix (Fin k) (Fin d) ℚ}
    {v : Fin d → ℚ}

structure Request where
  n : ℕ
  d : ℕ
  J : Matrix (Fin n) (Fin d) ℚ
  weights : Fin d → ℚ

def request : ValueEncoding Q Request :=
  (encProd Rational.vector (tableEnc ℚ)).comap
    (fun a => (List.ofFn a.weights,⟨a.n,a.d,a.J⟩)) (by
      rintro ⟨n,d,J,v⟩ ⟨m,k,K,u⟩ eq
      obtain ⟨z,y⟩ := Prod.mk.inj eq
      cases y
      cases List.ofFn_injective z
      rfl)

def src (d : ℕ) := d+1+3
def afterRows (n d : ℕ) := src d+n*d

def read : Prog :=
  .seq (.op (.load 27 0)) <| .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.alu .wordAdd 28 ![27,1])) <| .seq (.op (.load 26 28)) <|
  .seq (.op (.const 2 (.word 3))) <| .seq (.op (.alu .wordAdd 28 ![28,2])) <|
  .seq (.op (.alu .wordMul 3 ![26,27])) (.op (.alu .wordAdd 24 ![28,3]))

theorem read_spec (zero : s.regs 0 = .inl 0)
    (input : OutputsSlice s.mem 0 (request.encode ⟨n,d,J,v⟩)) (fit : afterRows n d+n < 2^w) :
    ∃ t, Exec w read s t 8 ∧ Args t (src d) (afterRows n d) n d ∧
      ArrayAt t w (src d) (flat J) ∧ ArrayAt t w 1 v ∧ t.mem = s.mem := by
  change OutputsSlice s.mem 0 (Rational.vector.encode (List.ofFn v) ++
    .inl n :: .inl d :: Rational.vector.encode (List.ofFn (flat J))) at input
  obtain ⟨weights,mat⟩ := splitCells input
  rw [vectorSlice] at weights
  rw [vectorCells,List.length_cons,List.length_ofFn,Nat.zero_add,outputsSlice_cons,
    outputsSlice_cons,vectorSlice] at mat
  have last : afterRows n d < 2^w := by omega
  unfold afterRows src at fit
  refine ⟨_,thenDo 7 (exec_read zero weights.1 (Nat.two_pow_pos w)
    (decide_eq_true (by omega : d < 2^w))) <|
    thenDo 6 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 5 (exec_wordAdd (u := d) (v := 1) rfl rfl (by omega)) <|
    thenDo 4 (exec_read (a := d+1) (v := .inl n) rfl (by exact mat.1) (by omega)
      (decide_eq_true (by omega : n < 2^w))) <|
    thenDo 3 (exec_word (by omega : 3 < 2^w)) <|
    thenDo 2 (exec_wordAdd (u := d+1) (v := 3) rfl rfl (by omega)) <|
    thenDo 1 (exec_wordMul (i := n) (j := d) rfl rfl (by omega) (by omega) (by omega))
      (exec_wordAdd (u := src d) (v := n*d) rfl rfl last),
    ⟨rfl,rfl,rfl,rfl⟩,⟨last,mat.2.2.2⟩,⟨by omega,weights.2⟩,rfl⟩

structure Capacity (w b n d : ℕ) : Prop where
  afterInput : afterRows n d ≤ b
  lastCell : last (workBase b n d) n d < 2^w
  terms : n*n*d < 2^w
  prod : d*d*n < 2^w

theorem Capacity.layout (h : Capacity w b n d) : Layout w (src d) b n d := by
  have := h.afterInput
  unfold afterRows src at this
  have hlast := h.lastCell
  unfold last matrixPtr prodPtr invPtr gramPtr at hlast
  refine ⟨h.afterInput,?_,?_,h.terms⟩
  · unfold free gramSpace Elimination.scratch
    omega
  · unfold workBase start at hlast
    omega

theorem Capacity.space (h : Capacity w b n d) (le : k ≤ n) :
    Space w (workBase b n d) (start b n) k d := by
  have left := h.afterInput
  unfold afterRows src at left
  refine ⟨by unfold start; omega,Nat.add_le_add_left (Nat.mul_le_mul_right d le) _,?_,
    (Nat.mul_le_mul_right d (Nat.mul_le_mul le le)).trans_lt h.terms,
    (Nat.mul_le_mul_left _ le).trans_lt h.prod⟩
  apply lt_of_le_of_lt _ h.lastCell
  unfold last matrixPtr prodPtr invPtr gramPtr
  gcongr

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM
