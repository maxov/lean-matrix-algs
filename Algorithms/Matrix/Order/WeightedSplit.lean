import Algorithms.Matrix.Order.StrictSide

/-! A fixed program giving the strict side with larger weighted second moment about a lower weighted median. Break equal moments toward the lower side. -/
namespace MatrixAlgorithms.Tournament
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n p q z w : ℕ} {s t : D} {xs : List (Fin n)} {x d : Vec n} {a : ℝ}

def splitMask (x d : Vec n) : Vec n :=
  let a := lower x d
  fun i => side (decide (score x d a < 0)) a (x i)

def splitSides : Block :=
  .seq weightedMedian <| .seq moments <|
  .branch (.test .lt ![11,20]) (makeMask true) (makeMask false)

def splitTime (n : ℕ) := 44+97*n+19*(n*Nat.log 2 n)

theorem splitSides_spec (zero : s.regs 0 = .inl 0)
    (input : OutputsSlice s.mem 0 (Vector.pairEnc.encode ⟨n,d,x⟩))
    (wide : 8 ≤ w) (room : 6*n+3 < 2^w)
    (nn : ∀ i, 0 ≤ d i) (pos : 0 < ∑ i, d i) :
    ∃ t, ExecWithin w splitSides s t (splitTime n-1) ∧
      slice 0 vectorEnc w (List.ofFn (splitMask x d)) t := by
  have len : s.mem 0 = .inl n := by
    change OutputsSlice s.mem 0 (vectorEnc.encode (List.ofFn d) ++ vectorEnc.encode (List.ofFn x)) at input
    exact (vector_slice.mp (splitCells input).1).1
  obtain ⟨m,mid,center,h,fr⟩ := weightedMedian_spec zero input wide room nn pos
  obtain ⟨u,work,res,off,keep,g,mem⟩ := moments_spec (w := w) h center (by omega)
  have test := lt_eval w res off
  let high := decide (score x d (lower x d) < 0)
  obtain ⟨t,run,out,ptr,head⟩ := makeMask_spec (w := w) high g keep (by omega)
  have select : ExecWithin (M := real) w
      (.branch (.test .lt ![11,20]) (makeMask true) (makeMask false)) u t (n*10+7) := by
    change _ = some high at test
    cases eq : high <;> rw [eq] at run test
    · exact ⟨_,by omega,.branch_neg test run⟩
    exact ⟨_,by omega,.branch_pos test run⟩
  have first := head.trans ((congrFun mem 0).trans ((fr 0 (by omega)).trans len))
  refine ⟨t,(mid.seq (work.seq select)).mono ?_,vector_result ptr (by omega) first out⟩
  rw [weightedMedianTime,weightedTime,sort_bound,splitTime]
  omega

theorem split_program (wide : 8 ≤ w) (room : 6*n+3 < 2^w)
    (nn : ∀ i, 0 ≤ d i) (pos : 0 < ∑ i, d i) (x : Vec n) :
    ∃ j, ExecutesSlice w (splitSides.program 0)
      (.initList (.inl 0) (Vector.pairEnc.encode ⟨n,d,x⟩))
      (vectorEnc.encode (List.ofFn (splitMask x d))) j ∧ j ≤ splitTime n := by
  have pc : splitSides.size < 2^w := lt_of_lt_of_le (by decide : splitSides.size < 2^8)
    (Nat.pow_le_pow_right (by decide) wide)
  obtain ⟨t,⟨j,le,run⟩,out⟩ := splitSides_spec (x := x)
    rfl (initial_slice _) wide room nn pos
  exact ⟨_,out.halt run pc,by unfold splitTime at *; omega⟩

end
end MatrixAlgorithms.Tournament
