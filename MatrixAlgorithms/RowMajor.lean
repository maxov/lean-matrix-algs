import MatrixAlgorithms.Flat
import MatrixAlgorithms.VectorInput

/-! The contiguous row-major layout used by the dense arithmetic kernels.
Two dimension words precede a length-prefixed vector of entries. -/
namespace MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

def tableEnc (K : Type := ℝ) [Field K] [LinearOrder K] : ValueEncoding (ordered K) (Table K) :=
  (encProd encWord (encProd encWord (encList encField))).comap
    (fun a => (a.m, a.n, List.ofFn (flat a.A))) (by
      rintro ⟨m,n,A⟩ ⟨r,c,B⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,eq⟩ := h
      rw [flat_injective (List.ofFn_injective eq)])

instance : RealEncodable Table := ⟨tableEnc⟩

structure Square (K : Type := ℝ) where
  n : ℕ
  A : Matrix (Fin n) (Fin n) K

def Square.table {K : Type} (a : Square K) : Table K := ⟨a.n,a.n,a.A⟩

def squareEnc (K : Type := ℝ) [Field K] [LinearOrder K] : ValueEncoding (ordered K) (Square K) :=
  (tableEnc K).comap Square.table (by
    rintro ⟨n,A⟩ ⟨m,B⟩ h
    have : n = m := congrArg Table.m h
    subst m
    simp [Square.table] at h
    rw [h])

instance : RealEncodable Square := ⟨squareEnc⟩

variable {p m n w : ℕ} {s : D} {a : Table}

theorem cells (a : Table) : tableEnc.encode a =
    .inl a.m :: .inl a.n :: vectorEnc.encode (List.ofFn (flat a.A)) := rfl

theorem table_length (a : Table) : (tableEnc.encode a).length = 3 + a.m*a.n := by
  rw [cells, List.length_cons, List.length_cons, vector_length]; omega

structure Stored (s : D) (p : ℕ) (a : Table) : Prop where
  rows : s.mem p = .inl a.m
  cols : s.mem (p+1) = .inl a.n
  len : s.mem (p+2) = .inl (a.m*a.n)
  data : Holds s (p+3) (flat a.A)

theorem table_slice : OutputsSlice s.mem p (tableEnc.encode a) ↔ Stored s p a := by
  rw [cells, outputsSlice_cons, outputsSlice_cons, vector_slice]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩, fun h => ⟨h.rows,h.cols,h.len,h.data⟩⟩

theorem dimensions (valid : ∀ v ∈ tableEnc.encode a, admissible w v = true) :
    a.m < 2^w ∧ a.n < 2^w := by
  rw [cells] at valid
  exact ⟨of_decide_eq_true (valid _ (List.mem_cons_self ..)),
    of_decide_eq_true (valid _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))⟩

theorem table_result {ret : Reg} (ptr : s.regs ret = .inl p)
    (room : p+3+a.m*a.n ≤ 2^w) (hm : a.m < 2^w) (hn : a.n < 2^w)
    (data : Stored s p a) : slice ret tableEnc w a s := by
  refine ⟨p,ptr,by omega,by rw [table_length]; omega,table_slice.mpr data,?_⟩
  rw [cells,vector_cells]
  intro v hv
  simp only [List.mem_cons,List.mem_ofFn] at hv
  rcases hv with rfl|rfl|rfl|⟨i,rfl⟩
  · exact decide_eq_true hm
  · exact decide_eq_true hn
  · exact decide_eq_true (show a.m*a.n < 2^w by omega)
  · rfl

theorem cell {A : Mat m n} (data : Holds s p (flat A)) (i : Fin m) (j : Fin n) :
    s.mem (p + (j.val+n*i.val)) = .inr (A i j) :=
  (data (finProdFinEquiv (i,j))).trans (congrArg Sum.inr (flat_apply A i j))

/-- The full first table starts at address zero. The counter bound in 2 is
the number of entries. Registers 4 and 5 point to the first entry and the
first cell after the table. -/
def tableHeader : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.const 2 (.word 2))) <|
  .seq (.op (.load 2 2)) <| .seq (.op (.const 4 (.word 3))) (.op (.alu .wordAdd 5 ![4,2]))

structure Header (s : D) (a : Table) : Prop extends Bounds s (a.m*a.n) where
  zero : s.regs 0 = .inl 0
  first : s.regs 4 = .inl 3
  next : s.regs 5 = .inl (3+a.m*a.n)

theorem header_spec (zero : s.regs 0 = .inl 0) (h : Stored s 0 a)
    (fit : 3+a.m*a.n < 2^w) :
    ∃ d, Exec w tableHeader s d 5 ∧ Header d a ∧ d.mem = s.mem := by
  unfold tableHeader
  refine ⟨_, thenDo 4 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 3 (exec_word (by omega : 2 < 2^w)) <|
    thenDo 2 (exec_read (a := 2) (v := .inl (a.m*a.n)) rfl h.len (by omega)
      (decide_eq_true (show a.m*a.n < 2^w by omega))) <|
    thenDo 1 (exec_word (by omega : 3 < 2^w))
      (exec_wordAdd (u := 3) (v := a.m*a.n) rfl rfl fit),
    ⟨⟨rfl,rfl⟩,zero,rfl,rfl⟩,rfl⟩

end
end MatrixAlgorithms.Dense
