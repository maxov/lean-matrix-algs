import Algorithms.Laplacian.Solve.Refinement.SparseCost
import Algorithms.Graph.Incidence.Degree

namespace GraphAlgorithms.Refinement
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open MatrixAlgorithms.SparseFactor MatrixAlgorithms.Preconditioned
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {w n m p q u : ℕ} {s t : D}

def localData (a : Problem) : Raw a.n a.n :=
  ⟨rfl,[],fun i => a.x i+(a.G.degree i+a.G.degree i)⟩

theorem local_eq (a : Problem) (pos : ∀ i, 0 < a.x i) :
    localData a = (localFactor a.G a.x pos).raw := rfl

/-- The length of the whole factor, three empty arrays and the diagonal length. -/
def header : Block := .seq (.op (.const 8 (.word 4))) <| .seq (.op (.alu .wordAdd 8 ![14,8])) <|
  .seq (Dense.putWord 8) <| .seq (Dense.putWord 0) <| .seq (Dense.putWord 0) <|
  .seq (Dense.putWord 0) (Dense.putWord 14)

def words (n : ℕ) : Cells := [.inl (n+4),.inl 0,.inl 0,.inl 0,.inl n]

theorem header_spec (h : Header s n) (dst : s.regs 4 = .inl p) (room : p+5+n < 2^w) :
    ∃ t, Exec w header s t 12 ∧ t.regs 4 = .inl (p+5) ∧ OutputsSlice t.mem p (words n) ∧
      Outside s t p 5 := by
  unfold header
  refine ⟨_,thenDo 11 (exec_word (by omega : 4 < 2^w)) <|
    thenDo 10 (exec_wordAdd (u := n) (v := 4) (by exact h.rows) rfl (by omega)) <|
    thenDo 8 (Dense.put_spec (p := p) (v := n+4) (by exact dst) (by exact h.one) rfl
      (by omega) (by omega)) <|
    thenDo 6 (Dense.put_spec (p := p+1) (v := 0) rfl (by exact h.one) (by exact h.zero)
      (by omega) (by omega)) <|
    thenDo 4 (Dense.put_spec (p := p+2) (v := 0) rfl (by exact h.one) (by exact h.zero)
      (by omega) (by omega)) <|
    thenDo 2 (Dense.put_spec (p := p+3) (v := 0) rfl (by exact h.one) (by exact h.zero)
      (by omega) (by omega))
      (Dense.put_spec (p := p+4) (v := n) rfl (by exact h.one) (by exact h.rows)
        (by omega) (by omega)),rfl,?_,?_⟩
  · simp [words,Data.set,Data.write,Function.update_apply,OutputsSlice]
    intro i hi
    interval_cases i <;> simp
  · intro j hj
    simp only [Data.set,Data.write,Function.update_apply]
    split_ifs <;> first | rfl | omega

theorem packed_local (a : Problem) : packed a (localData a) =
    words a.n ++ List.ofFn fun i => Sum.inr (α := ℕ) ((localData a).pivot i) := by
  rw [packed,cells_encode,cells_length,cells]
  change _ :: ((indexEnc.encode (indices (entries ([] : List (Edit a.n))).row) ++
    (indexEnc.encode (indices (entries ([] : List (Edit a.n))).col) ++
    vectorEnc.encode (List.ofFn (entries ([] : List (Edit a.n))).value))) ++
    vectorEnc.encode (List.ofFn (localData a).pivot)) = _
  rw [index_cells,index_cells,vector_cells,vector_cells]
  simp [words,localData]

theorem output_local (a : Problem) (head : OutputsSlice s.mem p (words a.n))
    (data : Holds s (p+5) (localData a).pivot) :
    OutputsSlice s.mem p (packed a (localData a)) := by
  rw [packed_local]
  apply joinSlices head
  intro j hj
  simp only [List.length_ofFn] at hj
  rw [List.getElem_ofFn]
  exact data ⟨j,hj⟩

def pivotSum : Block := .seq (.op (.alu .add 10 ![9,9])) (.op (.alu .add 8 ![8,10]))

theorem pivotSum_spec : Binary pivotSum (fun d v => d+(v+v)) 2 := by
  refine ⟨rfl,?_⟩
  intro w s d v hd hv
  exact ⟨_,(exec_add (dst := 10) hv hv).seq (exec_add (a := 8) (b := 10) (dst := 8)
    (x := d) (y := v+v) (by exact hd) rfl),rfl,by
      intro i hi; simp at hi; simp [Data.set,hi],fun _ _ => rfl⟩

end
end GraphAlgorithms.Refinement
