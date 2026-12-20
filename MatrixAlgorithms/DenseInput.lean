import MatrixAlgorithms.Dense
import MatrixAlgorithms.VectorInput

/-! A vector followed by a list of rows, using Frontier's standard encodings.
The vector fixes the column count even when there are no rows. -/
namespace MatrixAlgorithms
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib Kernel
noncomputable section

namespace Dense

structure Input where
  m : ℕ
  n : ℕ
  A : Matrix (Fin m) (Fin n) ℝ
  x : Vec n

def rows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) := List.ofFn fun i => List.ofFn (A i)

def pack (a : Input) := (List.ofFn a.x, rows a.A)

theorem pack_injective : Function.Injective pack := by
  rintro ⟨m,n,A,x⟩ ⟨r,c,B,y⟩ h
  obtain ⟨hx, ha⟩ := Prod.mk.inj h
  have hn : n = c := by simpa using congrArg List.length hx
  have hm : m = r := by simpa [rows] using congrArg List.length ha
  subst r c
  dsimp only [rows] at hx ha
  have hab : A = B := Matrix.ext fun i j => congrFun (List.ofFn_injective
    (congrFun (List.ofFn_injective ha) i)) j
  rw [hab, List.ofFn_injective hx]

def enc : ValueEncoding real Input :=
  (encProd vectorEnc (encList vectorEnc)).comap pack pack_injective

instance : RealEncodable Input := ⟨enc⟩

def size (a : Input) := a.n + 2 + a.m * (a.n+1)

variable {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}

theorem stride (A : Matrix (Fin m) (Fin n) ℝ) (l : List ℝ) (h : l ∈ rows A) :
    (vectorEnc.encode l).length = n+1 := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
  exact vector_length _

theorem rows_length (A : Matrix (Fin m) (Fin n) ℝ) :
    ((encList vectorEnc).encode (rows A)).length = m*(n+1)+1 := by
  rw [encList_encode, List.length_cons, List.length_flatMap_of_forall_length_eq (stride A),
    rows, List.length_ofFn]

theorem length (a : Input) : (enc.encode a).length = size a := by
  change (vectorEnc.encode (List.ofFn a.x) ++ (encList vectorEnc).encode (rows a.A)).length = _
  rw [List.length_append, vector_length, rows_length, size]
  omega

theorem unpack_rows {s : D} (h : OutputsSlice s.mem p ((encList vectorEnc).encode (rows A))) :
    s.mem p = .inl m ∧ Rows s (p+2) A := by
  have nr : (rows A).length = m := List.length_ofFn
  rw [encList_encode, nr, outputsSlice_cons] at h
  refine ⟨h.1, ?_⟩
  intro i j
  have e := List.getElem?_flatMap_mul_add _ _ _ (stride A)
    (show i.val < (rows A).length by rw [nr]; exact i.isLt)
    (show j.val+1 < n+1 by omega)
  unfold rows at e
  rw [List.getElem_ofFn, vector_cells, List.getElem?_cons_succ,
    List.getElem?_ofFn, dite_eq_left j.isLt] at e
  obtain ⟨hi, val⟩ := List.getElem?_eq_some_iff.mp e
  rw [show p+2+i.val*(n+1)+j.val = p+1+(i.val*(n+1)+(j.val+1)) by omega]
  exact (h.2 _ hi).trans val

/-- Expose all input coordinates from a slice. Additional inputs may follow it. -/
theorem unpack {a : Input} {s : D} (h : OutputsSlice s.mem 0 (enc.encode a)) :
    s.mem 0 = .inl a.n ∧ Holds s 1 a.x ∧ s.mem (a.n+1) = .inl a.m ∧ Rows s (a.n+3) a.A := by
  obtain ⟨x, mat⟩ := MatrixAlgorithms.split
    (l := vectorEnc.encode (List.ofFn a.x)) (r := (encList vectorEnc).encode (rows a.A)) h
  rw [zero_add,vector_length] at mat
  exact ⟨(vector_slice.mp x).1, (vector_slice.mp x).2, unpack_rows mat⟩

end Dense
end
end MatrixAlgorithms
