import Algorithms.Matrix.Vector.Pipeline

/-! Publish an in-place pass on encoded pairs. A later consumer can
read the pointers again, or keep them live via Pipeline.map. -/
namespace MatrixAlgorithms.Pipeline
open MatrixAlgorithms.Vector Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {f g : ℝ → ℝ → ℝ}

theorem pair_length (a : PairInput) : (pairEnc.encode a).length = a.n+1+(a.n+1) := by
  change (vectorEnc.encode (List.ofFn a.x) ++ vectorEnc.encode (List.ofFn a.y)).length = _
  rw [List.length_append,vector_length,vector_length]

def pairTarget : Routine.Target inputs where
  encoding := pairEnc
  ret := 0
  read := by
    rintro w a t ⟨zero,h,_,size⟩
    refine ⟨0,zero,Nat.two_pow_pos _,by simpa using size,h,?_⟩
    have fit : a.n < 2^w := by rw [pair_length] at size; omega
    have valid (x : Vec a.n) : ∀ u ∈ vectorEnc.encode (List.ofFn x), admissible w u = true := by
      rw [vector_cells]
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact decide_eq_true fit
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
      rfl
    intro u hu
    exact (List.mem_append.mp (show u ∈ vectorEnc.encode (List.ofFn a.x) ++
      vectorEnc.encode (List.ofFn a.y) from hu)).elim (valid a.x _) (valid a.y _)

def storedMap (e : Scalar f) : Routine inputs inputs (replace f) := by
  refine ((load.andThen (map e)).call.view ?_).routine
  rintro w a s t ⟨_,cells,wide,size⟩ ⟨left,_,right,_⟩ ⟨d,loaded,mapped⟩
  refine ⟨left.zero, ?_, wide, by rw [pair_length] at size ⊢; exact size⟩
  rw [← loaded.mem_eq] at cells
  obtain ⟨x,y⟩ := MatrixAlgorithms.split (l := vectorEnc.encode (List.ofFn a.x))
    (r := vectorEnc.encode (List.ofFn a.y)) cells
  rw [vector_length, zero_add] at y
  have rest := mapped a.n (vector_slice.mp x).1
  -- Both vectors have live values. Only the right length word needs the frame.
  have keepLength := rest (a.n+1) (.inr (Nat.add_comm 1 a.n).le)
  apply joinSlices (l := vectorEnc.encode (List.ofFn (replace f a).x))
    (r := vectorEnc.encode (List.ofFn a.y)) (vector_slice.mpr ⟨left.length,left.values⟩)
  rw [vector_length, zero_add, replace]
  exact vector_slice.mpr ⟨keepLength.trans (vector_slice.mp y).1, right⟩

def reloadSum (p : Scalar f) (q : Scalar g) := (storedMap p).via load ((collect q).andThen save)

theorem reload_time (p : Scalar f) (q : Scalar g) (a : PairInput) :
    (reloadSum p q).cost a = (mapSum p q).cost a + 5 := by
  change 5 + ((p.cost+9)*a.n+3) + 5 + ((q.cost+8)*a.n+4+1) =
    5 + ((p.cost+9)*a.n+3) + ((q.cost+8)*a.n+4) + 1 + 5
  omega

end
end MatrixAlgorithms.Pipeline
