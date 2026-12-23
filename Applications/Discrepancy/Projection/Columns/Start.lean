import Applications.Discrepancy.Projection.Columns.Products

/-! The only inputs are the weights and the two original matrices.
Place the projector workspace beyond the energy matrix. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
open Matrix MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p q r w b i j k : ℕ} {s t a : X}
    {J : Matrix (Fin n) (Fin d) ℚ} {v : Fin d → ℚ}
    {E P : Matrix (Fin d) (Fin d) ℚ} {c : Fin d}

structure Problem extends Request where
  E : Matrix (Fin d) (Fin d) ℚ

def input : ValueEncoding Q Problem :=
  (encProd request (squareEnc ℚ)).comap (fun x => (x.toRequest,⟨x.d,x.E⟩)) (by
    rintro ⟨a,E⟩ ⟨b,F⟩ h
    obtain ⟨rfl,eq⟩ := Prod.mk.inj h
    cases eq
    rfl)

def reserve : Prog :=
  .seq (.op (.const 2 (.word 3))) <| .seq (.op (.alu .wordAdd 24 ![24,2])) <|
  .seq (.op (.alu .wordMul 3 ![27,27])) (.op (.alu .wordAdd 24 ![24,3]))

def beginScan : Prog := .seq read reserve

theorem begin_spec (h : Capacity w (base n d) n d) (zero : s.regs 0 = .inl 0)
    (data : OutputsSlice s.mem 0 (input.encode ⟨⟨n,d,J,v⟩,E⟩)) :
    ∃ t, Exec w beginScan s t 12 ∧ Args t (src d) (base n d) n d ∧
      ArrayAt t w (src d) (flat J) ∧ ArrayAt t w 1 v ∧
      ArrayAt t w (energyBase n d) (flat E) ∧ t.mem (d+1) = .inl n := by
  change OutputsSlice s.mem 0 (request.encode ⟨n,d,J,v⟩ ++
    .inl d :: .inl d :: Rational.vector.encode (List.ofFn (flat E))) at data
  obtain ⟨req,en⟩ := splitCells data
  have fit := h.layout.fit
  unfold workBase start base energyBase at fit
  have last : base n d < 2^w := by unfold base energyBase; omega
  obtain ⟨a,go,g,mat,wt,mem⟩ := read_spec (w := w) (J := J) (v := v) zero req (by omega)
  change OutputsSlice s.mem 0 (Rational.vector.encode (List.ofFn v) ++
    .inl n :: .inl d :: Rational.vector.encode (List.ofFn (flat J))) at req
  have head := (splitCells req).2
  rw [vectorCells,List.length_cons,List.length_ofFn,Nat.zero_add,outputsSlice_cons] at head
  have eq : (request.encode ⟨n,d,J,v⟩).length = afterRows n d := by
    change (Rational.vector.encode (List.ofFn v) ++
      .inl n :: .inl d :: Rational.vector.encode (List.ofFn (flat J))).length = _
    rw [vectorCells,vectorCells,List.length_append]
    simp only [List.length_cons,List.length_ofFn,afterRows,src]
    omega
  rw [eq,Nat.zero_add,outputsSlice_cons,outputsSlice_cons,vectorSlice] at en
  have hd := h.layout.cols
  refine ⟨_,go.seq <| thenDo 3 (exec_word (by omega : 3 < 2^w)) <|
    thenDo 2 (exec_wordAdd (u := afterRows n d) (v := 3) (by exact g.base) rfl (by omega)) <|
    thenDo 1 (exec_wordMul (i := d) (j := d) (by exact g.cols) (by exact g.cols) hd hd (by omega))
      (exec_wordAdd (u := energyBase n d) (v := d*d) rfl rfl last),
    ⟨rfl,g.rows,g.cols,g.src⟩,mat.keep rfl,wt.keep rfl,
    ⟨last,fun i => (congrFun mem _).trans (en.2.2.2 i)⟩,(congrFun mem _).trans head.1⟩

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
