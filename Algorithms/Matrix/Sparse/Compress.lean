import Algorithms.Matrix.Sparse.Theory.Compress
import Algorithms.Matrix.Sparse.Layout
import Algorithms.Matrix.Indexed.SelectPack

/-! Copy a sparse matrix without explicit zeros. Output the original
positions first, followed by the three standard coordinate arrays. -/
noncomputable section
namespace MatrixAlgorithms.COO
open Kernel Indexed.Select Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {m n z w k p r c v : ℕ} {s : D} {A : COO m n z} {j : Fin k → Fin z}

def compressCols (A : COO m n z) : List (FieldSpec z) :=
  [(none,fun i => .inl i.val), (some 7,fun i => .inl (A.row i).val),
   (some 5,fun i => .inl (A.col i).val), (some 6,fun i => .inr (A.value i))]

def compress : Block := packMany [none,some 7,some 5,some 6]

def compressed (A : COO m n z) (j : Fin k → Fin z) :=
  indexEnc.encode (indices j) ++ triplesEnc.encode (A.retain j).triples

theorem compressed_length (A : COO m n z) (j : Fin k → Fin z) :
    (A.compressed j).length = 4*(k+1) := by
  rw [compressed,List.length_append,index_length,triples_length]
  unfold height weights columns
  omega

theorem compressed_eq (h : Selection A.value j) :
    payload A.value (compressCols A) = A.compressed j := by
  change _ = indexEnc.encode (indices j) ++
    (indexEnc.encode (indices (A.row ∘ j)) ++ (indexEnc.encode (indices (A.col ∘ j)) ++
      vectorEnc.encode (List.ofFn (A.value ∘ j))))
  unfold Selection at h
  simp only [payload,compressCols,List.flatMap_cons,List.flatMap_nil,List.append_nil,packed,
    ← h,List.length_ofFn,List.map_ofFn,index_cells,vector_cells]
  rfl

theorem compress_spec (h : Selection A.value j) (bounds : Bounds s z)
    (row : s.regs 7 = .inl r) (col : s.regs 5 = .inl c) (val : s.regs 6 = .inl v)
    (dest : s.regs 4 = .inl p) (mat : Arrays s r c v A)
    (hr : r+z ≤ p) (hc : c+z ≤ p) (hv : v+z ≤ p)
    (hm : m < 2^w) (hn : n < 2^w) (room : p+4*(k+1) < 2^w) :
    ∃ t, ExecWithin w compress s t (44*z+36) ∧
      t.regs 4 = .inl (p+4*(k+1)) ∧ OutputsSlice t.mem p (A.compressed j) ∧
      (∀ a, Saved a → t.regs a = s.regs a) ∧ Outside s t p (4*(k+1)) := by
  have cols (a) (ha : a ∈ compressCols A) :
      Source s p a.2 a.1 ∧ ∀ i, admissible w (a.2 i) := by
    simp only [compressCols,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · exact ⟨⟨fun _ => rfl,by simp only; decide⟩,fun i => decide_eq_true (by omega : i.val < 2^w)⟩
    · exact ⟨⟨⟨by decide,r,row,hr,mat.row⟩,by simp only; decide⟩,fun i => decide_eq_true ((A.row i).isLt.trans hm)⟩
    · exact ⟨⟨⟨by decide,c,col,hc,mat.col⟩,by simp only; decide⟩,fun i => decide_eq_true ((A.col i).isLt.trans hn)⟩
    exact ⟨⟨⟨by decide,v,val,hv,mat.weight⟩,by simp only; decide⟩,fun _ => rfl⟩
  obtain ⟨t,ex,ptr,out,reg,fr⟩ := packMany_spec (compressCols A) bounds dest cols val hv
    mat.weight (by rw [compressed_eq h,compressed_length]; exact room)
  rw [compressed_eq h,compressed_length] at ptr fr
  rw [compressed_eq h] at out
  exact ⟨t,ex.mono (by change 4*(z*11+9) ≤ _; omega),ptr,out,reg,fr⟩

end MatrixAlgorithms.COO
