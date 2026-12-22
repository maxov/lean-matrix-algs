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

def storedMap (e : Scalar f) : Routine inputs inputs (replace f) where
  code := (load.andThen (map e)).code
  cost := (load.andThen (map e)).cost
  effect := (load.andThen (map e)).effect
  call := by
    rintro w a s h
    obtain ⟨t,exec,out,eff⟩ := (load.andThen (map e)).call w a s h
    refine ⟨_,exec,?_,eff⟩
    obtain ⟨d,first,last⟩ := eff
    change Frame Set.univ ∅ s d at first
    change vectorFrame d t at last
    change pairReady w (replace f a) t at out
    have old := MatrixAlgorithms.split (l := vectorEnc.encode (List.ofFn a.x))
      (r := vectorEnc.encode (List.ofFn a.y)) h.2.1
    rw [vector_length,zero_add] at old
    have len := (vector_slice.mp old.1).1
    have rest := last a.n ((first.mem _ (by simp)).trans len)
    refine ⟨out.1.zero,?_,h.2.2.1,(pair_length _).le.trans ((pair_length a).ge.trans h.2.2.2)⟩
    apply joinSlices (l := vectorEnc.encode (List.ofFn (replace f a).x))
      (r := vectorEnc.encode (List.ofFn a.y)) (vector_slice.mpr ⟨out.1.length,out.1.values⟩)
    rw [vector_length,zero_add]
    exact fun j hj => (rest _ (by simp only [replace]; omega)).trans ((first.mem _ (by simp)).trans (old.2 j hj))

def reloadSum (p : Scalar f) (q : Scalar g) := (storedMap p).via load ((collect q).andThen save)

theorem reload_time (p : Scalar f) (q : Scalar g) (a : PairInput) :
    (reloadSum p q).cost a = (mapSum p q).cost a + 5 := by
  change 5 + ((p.cost+9)*a.n+3) + 5 + ((q.cost+8)*a.n+4+1) =
    5 + ((p.cost+9)*a.n+3) + ((q.cost+8)*a.n+4) + 1 + 5
  omega

end
end MatrixAlgorithms.Pipeline
