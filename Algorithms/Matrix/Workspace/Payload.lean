import Algorithms.Machine.Record.Fold
import Algorithms.Matrix.Sparse.Encoding
import Algorithms.Matrix.Vector.Pointwise
import Algorithms.Matrix.Workspace.Output

/-! Update the trailing vector of a packed record in place. For a coordinate table the prefix contains the dimensions of the three arrays and the two index arrays. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

def zipTail (p q : Slot) (j : Page) (op : Block) : Program :=
  invokeWith [(1,33),(2,p),(4,q),(5,slot j)] (update (.seq (pair 4) op))

theorem zipTail_spec {op : Block} {f : ℝ → ℝ → ℝ}
    (ok : Binary op f b) (h : Ready w a s) (ne : i ≠ j) (len : get s p = .inl n)
    (ptr : get s q = .inl (base a i+l.length)) (src : Packed a s i (l ++ fields x))
    (rhs : Stored a s j y) :
    ∃ t, ExecWithin w (zipTail p q j op) s t (7+n*(4+b+3+2)) ∧
      Packed a t i (l ++ fields (fun v => f (x v) (y v))) ∧ Changed a s t i := by
  have size := src.size
  rw [List.length_append,fields,List.length_ofFn] at size
  let data := l ++ fields (fun v => f (x v) (y v))
  let P (mem : ℕ → Cell) := OutputsSlice mem (base a i) data
  rw [show 7+n*(4+b+3+2) = 4+(1+(n*(4+b+3+2)+2)) by omega]
  suffices ∃ t, ExecWithin w (zipTail p q j op) s t (4+(1+(n*(4+b+3+2)+2))) ∧
      P t.mem ∧ Changed a s t i by
    obtain ⟨t,run,out,fr⟩ := this
    exact ⟨_,run,⟨by simpa [fields] using size,out⟩,fr⟩
  unfold zipTail
  apply page_spec P h (by simp only [List.map_cons,List.map_nil]; decide)
  intro d mem setup
  simp only [List.map_cons,List.map_nil,List.cons.injEq,h.one,h.ptr,len,ptr] at setup
  obtain ⟨one,num,first,second,_⟩ := setup
  have := h.room i
  have := h.room j
  have := separated a ne
  obtain ⟨prev,vals⟩ := splitCells src.data
  have left : Holds d (base a i+l.length) x := by
    intro v
    rw [mem]
    simpa [fields] using vals v.val (by simp [fields])
  obtain ⟨e,run,_,out,_,fr⟩ := Kernel.zip_spec (w := w) (y := y) ok ⟨one,num⟩
    first second first (by decide) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) left (fun v => (congrFun mem _).trans (rhs.data v))
  refine ⟨e,run.within,joinSlices (Record.keepSlice prev ?_) ?_,fun v hv => fr v (by omega)⟩
  · intro v _ hi
    exact (fr _ (.inl hi)).trans (congrFun mem _)
  intro v hv
  rw [fields,List.length_ofFn] at hv
  simpa [fields] using out ⟨v,hv⟩

def pattern (A : COO m n z) : Cells :=
  indexEnc.encode (indices A.row) ++ (indexEnc.encode (indices A.col) ++ [.inl z])

theorem pattern_length (A : COO m n z) : (pattern A).length = COO.weights z := by
  rw [pattern,List.length_append,List.length_append,index_length,index_length,List.length_singleton,COO.weights,COO.columns]
  omega

theorem pattern_fields (A : COO m n z) :
    COO.triplesEnc.encode A.triples = pattern A ++ fields A.value := by
  change indexEnc.encode (indices A.row) ++
    (indexEnc.encode (indices A.col) ++ vectorEnc.encode (List.ofFn A.value)) = _
  rw [vector_cells,pattern,List.append_assoc,List.append_assoc]
  rfl


def divideWeights (p q : Slot) (j : Page) := zipTail p q j (checkedDiv 8 9 10)

theorem divideWeights_spec {A B : COO m n z} {v : Vec z}
    (h : Ready w a s) (ne : i ≠ j) (len : get s p = .inl z)
    (ptr : get s q = .inl (base a i+COO.weights z))
    (src : Packed a s i (COO.triplesEnc.encode A.triples)) (rhs : Stored a s j v)
    (same : pattern A = pattern B) (eq : (fun i => A.value i / v i) = B.value) :
    ∃ t, ExecWithin w (divideWeights p q j) s t (7+z*13) ∧
      Packed a t i (COO.triplesEnc.encode B.triples) ∧ Changed a s t i := by
  rw [pattern_fields] at src ⊢
  rw [← pattern_length A] at ptr
  rw [← same,← eq]
  exact zipTail_spec divide h ne len ptr src rhs

end
end MatrixAlgorithms.Workspace
