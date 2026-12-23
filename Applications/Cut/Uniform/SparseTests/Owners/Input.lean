import Applications.Cut.Uniform.SparseTests.Owners.Order
import Algorithms.Matrix.Sparse.Compact

/-! The source table has one optional owner for each level and vertex.
Code q is the empty entry. No edge memberships are part of the input. -/
namespace UniformCut.SparseTests.Owners
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {n m q k w b : ℕ} {s t : D} {src dst : Fin m → Fin n}
    {f : Fin k → Fin n → Option (Fin q)}

structure Input where
  n : ℕ
  m : ℕ
  k : ℕ
  q : ℕ
  src : Fin m → Fin n
  dst : Fin m → Fin n
  labels : Fin k → Fin n → Option (Fin q)

def code : Option (Fin q) → Fin (q+1)
  | none => Fin.last q
  | some i => i.castSucc

theorem inject : Function.Injective (code (q := q)) := by
  intro a b h
  cases a <;> cases b <;> simp [code,Fin.ext_iff] at h ⊢ <;> omega

def flat (f : Fin k → Fin n → Option (Fin q)) (i : Fin (k*n)) : Fin (q+1) :=
  code (f i.divNat i.modNat)

theorem get_flat (l : Fin k) (x : Fin n) :
    flat f (finProdFinEquiv (l,x)) = code (f l x) := by
  change code (f (finProdFinEquiv.symm (finProdFinEquiv (l,x))).1
    (finProdFinEquiv.symm (finProdFinEquiv (l,x))).2) = _
  rw [Equiv.symm_apply_apply]

def enc : ValueEncoding real Input :=
  (encProd indexEnc (encProd indexEnc (encProd encWord (encProd encWord
    (encProd encWord indexEnc))))).comap
    (fun a => (indices a.src,indices a.dst,a.n,a.q,a.k,indices (flat a.labels))) (by
      rintro ⟨n,m,k,q,r,c,f⟩ ⟨n',m',k',q',r',c',g⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨l,d,rfl,rfl,rfl,e⟩ := h
      have hm : m = m' := by simpa [indices] using congrArg List.length l
      subst m'
      have a : r = r' := funext fun i => Fin.ext (congrFun (List.ofFn_injective l) i)
      have b : c = c' := funext fun i => Fin.ext (congrFun (List.ofFn_injective d) i)
      have z : flat f = flat g := funext fun i => Fin.ext (congrFun (List.ofFn_injective e) i)
      have same : f = g := by
        funext i j
        exact inject (by rw [← get_flat,z,get_flat])
      rw [a,b,same])

abbrev fields (m : ℕ) := COO.columns m+m
abbrev table (m : ℕ) := fields m+4
abbrev start (n m k : ℕ) := table m+k*n
abbrev capacity (m k : ℕ) := 2*(m*(k+1))
abbrev columns (n m k : ℕ) := start n m k+1+capacity m k+1
abbrev limit (n m k : ℕ) := columns n m k+capacity m k

structure Space (n m k q w : ℕ) : Prop where
  room : limit n m k < 2^w
  dim : n < 2^w
  width : k+1 < 2^w
  tests : m+q < 2^w

structure DataAt (src dst : Fin m → Fin n) (f : Fin k → Fin n → Option (Fin q)) (s : D) : Prop where
  row : Indices s 1 src
  col : Indices s (COO.columns m) dst
  labels : Indices s (table m) (flat f)

theorem DataAt.keep (h : DataAt src dst f s)
    (rest : ∀ j, j < start n m k → t.mem j = s.mem j) : DataAt src dst f t := by
  unfold start table fields COO.columns at rest
  exact ⟨fun i => (rest _ (by omega)).trans (h.row i),
    fun i => (rest _ (by unfold COO.columns; omega)).trans (h.col i),
    fun i => (rest _ (by unfold table fields COO.columns; omega)).trans (h.labels i)⟩

theorem unpack (h : OutputsSlice s.mem 0 (enc.encode ⟨n,m,k,q,src,dst,f⟩)) :
    DataAt src dst f s ∧ s.mem 0 = .inl m ∧ s.mem (fields m) = .inl n ∧
      s.mem (fields m+1) = .inl q ∧ s.mem (fields m+2) = .inl k ∧
      s.mem (fields m+3) = .inl (k*n) := by
  obtain ⟨r,b⟩ := MatrixAlgorithms.split (l := indexEnc.encode (indices src))
    (r := indexEnc.encode (indices dst) ++ [.inl n,.inl q,.inl k] ++
      indexEnc.encode (indices (flat f))) (by rw [List.append_assoc]; exact h)
  rw [index_length,zero_add,List.append_assoc] at b
  obtain ⟨c,z⟩ := MatrixAlgorithms.split b
  rw [index_length,show m+1+(m+1) = fields m by unfold fields COO.columns; omega] at z
  simp only [List.cons_append,List.nil_append,outputsSlice_cons] at z
  obtain ⟨dim,count,levels,labels⟩ := z
  exact ⟨⟨(index_slice.mp r).2,(index_slice.mp c).2,(index_slice.mp labels).2⟩,
    (index_slice.mp r).1,dim,count,levels,(index_slice.mp labels).1⟩

end
end UniformCut.SparseTests.Owners
