import MatrixAlgorithms.SparseProduct
import MatrixAlgorithms.IndexedWork

/-! Three length-prefixed lists store a coordinate matrix. The row count
follows the lists. The next word is the column count, which also serves as
the vector length when a right operand follows. -/
namespace MatrixAlgorithms.COO
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib Kernel
noncomputable section

variable {m n z : ℕ}

def columns (z : ℕ) := z+1+1
def weights (z : ℕ) := columns z+z+1
def height (z : ℕ) := weights z+z
def width (z : ℕ) := height z+1

def triples (A : COO m n z) := (indices A.row, indices A.col, List.ofFn A.value)
abbrev triplesEnc : ValueEncoding real (List ℕ × List ℕ × List ℝ) :=
  encProd indexEnc (encProd indexEnc vectorEnc)

theorem triples_injective {A B : COO m n z} (h : A.triples = B.triples) : A = B := by
  rcases A with ⟨r,c,v⟩
  rcases B with ⟨r',c',v'⟩
  simp only [triples, Prod.mk.injEq] at h
  obtain ⟨rows,cols,vals⟩ := h
  have er : r = r' := funext fun i => Fin.ext (congrFun (List.ofFn_injective rows) i)
  have ec : c = c' := funext fun i => Fin.ext (congrFun (List.ofFn_injective cols) i)
  rw [er, ec, List.ofFn_injective vals]

@[simp] theorem triples_length (A : COO m n z) :
    (triplesEnc.encode A.triples).length = height z := by
  change (indexEnc.encode (indices A.row) ++ (indexEnc.encode (indices A.col) ++
    vectorEnc.encode (List.ofFn A.value))).length = _
  rw [List.length_append, List.length_append, index_length, index_length, vector_length]
  unfold height weights columns
  omega

structure Table where
  m : ℕ
  n : ℕ
  z : ℕ
  A : COO m n z

def tableEnc : ValueEncoding real Table :=
  (encProd triplesEnc (encProd encWord encWord)).comap (fun a => (a.A.triples, a.m, a.n)) (by
    rintro ⟨m,n,z,A⟩ ⟨m',n',z',B⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h,rfl,rfl⟩ := h
    have hz : z = z' := by simpa [triples] using congrArg (fun t => t.2.2.length) h
    subst z'
    rw [triples_injective h])

instance : RealEncodable Table := ⟨tableEnc⟩

structure Input extends Table where
  x : Vec n

def enc : ValueEncoding real Input :=
  (encProd triplesEnc (encProd encWord vectorEnc)).comap
    (fun a => (a.A.triples, a.m, List.ofFn a.x)) (by
      rintro ⟨⟨m,n,z,A⟩,x⟩ ⟨⟨m',n',z',B⟩,y⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h,rfl,hxy⟩ := h
      have hz : z = z' := by simpa [triples] using congrArg (fun t => t.2.2.length) h
      have hn : n = n' := by simpa using congrArg List.length hxy
      subst z' n'
      rw [triples_injective h, List.ofFn_injective hxy])

instance : RealEncodable Input := ⟨enc⟩

def size (a : Input) := width a.z + 1 + a.n

theorem length (a : Input) : (enc.encode a).length = size a := by
  change (triplesEnc.encode a.A.triples ++ (.inl a.m :: vectorEnc.encode (List.ofFn a.x))).length = _
  rw [List.length_append, triples_length, List.length_cons, vector_length]
  unfold size width
  omega

variable {s : D}

theorem unpack_arrays {p : ℕ} {A : COO m n z} (h : OutputsSlice s.mem p (triplesEnc.encode A.triples)) :
    s.mem p = .inl z ∧ Arrays s (p+1) (p+columns z) (p+weights z) A := by
  obtain ⟨rows, rest⟩ := MatrixAlgorithms.split (l := indexEnc.encode (indices A.row))
    (r := indexEnc.encode (indices A.col) ++ vectorEnc.encode (List.ofFn A.value)) h
  rw [index_length] at rest
  obtain ⟨cols, vals⟩ := MatrixAlgorithms.split rest
  rw [index_length] at vals
  have eq : p+(z+1)+(z+1)+1 = p+weights z := by unfold weights columns; omega
  rw [vector_slice, eq] at vals
  obtain ⟨num, ids⟩ := index_slice.mp rows
  have col := (index_slice.mp cols).2
  rw [show p+(z+1)+1 = p+columns z by unfold columns; omega] at col
  exact ⟨num, ids, col, vals.2⟩

theorem unpack {a : Input} (h : OutputsSlice s.mem 0 (enc.encode a)) :
    s.mem 0 = .inl a.z ∧ Arrays s 1 (columns a.z) (weights a.z) a.A ∧
    s.mem (height a.z) = .inl a.m ∧ s.mem (width a.z) = .inl a.n ∧
    Holds s (width a.z+1) a.x := by
  obtain ⟨arr, rest⟩ := MatrixAlgorithms.split (l := triplesEnc.encode a.A.triples)
    (r := .inl a.m :: vectorEnc.encode (List.ofFn a.x)) h
  rw [triples_length, zero_add, outputsSlice_cons, vector_slice] at rest
  obtain ⟨num, data⟩ := unpack_arrays arr
  simp only [zero_add] at data
  exact ⟨num, data, rest⟩

end
end MatrixAlgorithms.COO
