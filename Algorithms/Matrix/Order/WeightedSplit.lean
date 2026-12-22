import Algorithms.Matrix.Order.StrictSide

/-! A fixed program giving the strict side with larger weighted second moment about a lower weighted median. Break equal moments toward the lower side. -/
namespace MatrixAlgorithms.Tournament
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n p q z w : ℕ} {s t : D} {xs : List (Fin n)} {x d : Vec n} {a : ℝ}

def splitMask (x d : Vec n) : Vec n :=
  let a := lower x d
  fun i => side (decide (score x d a < 0)) a (x i)

def selectSide : Block :=
  .seq moments <|
  .branch (.test .lt ![11,20]) (makeMask true) (makeMask false)

def splitAt : Block := .seq medianAt selectSide

def splitSides : Block := .seq weightedMedian selectSide

def splitTime (n : ℕ) := 44+97*n+19*(n*Nat.log 2 n)

theorem selectSide_spec (h : Vectors x d s z q) (center : s.regs 19 = .inr (lower x d))
    (sep : z+n ≤ q) (room : q+n < 2^w) :
    ∃ t, ExecWithin w selectSide s t (1+(1+(1+(n*13+2)))+(n*10+7)) ∧
      Holds t z (splitMask x d) ∧ t.regs 0 = .inl 0 ∧ Outside s t z n := by
  obtain ⟨u,work,res,off,keep,g,mem⟩ := momentsAt_spec (w := w) h center (by omega) sep room.le
  have test := lt_eval w res off
  let high := decide (score x d (lower x d) < 0)
  obtain ⟨t,run,out,ptr,head⟩ := makeMaskAt_spec (w := w) high g keep
    (by omega) (by omega) sep room.le
  have select : ExecWithin (M := real) w
      (.branch (.test .lt ![11,20]) (makeMask true) (makeMask false)) u t (n*10+7) := by
    change _ = some high at test
    cases eq : high <;> rw [eq] at run test
    · exact ⟨_,by omega,.branch_neg test run⟩
    exact ⟨_,by omega,.branch_pos test run⟩
  exact ⟨t,work.seq select,out,ptr,fun i hi => (head i hi).trans (congrFun mem i)⟩

/-- Overwrite just the weights with the selected side. The keys and the gap
between the arrays are preserved. Use the cells following the keys for sorting. -/
theorem splitAt_spec (h : Bounds s n) (zero : s.regs 0 = .inl 0)
    (left : s.regs 4 = .inl z) (right : s.regs 5 = .inl q)
    (values : Holds s z d) (keys : Holds s q x)
    (sep : z+n ≤ q) (wide : 2 < 2^w) (room : q+n+4*n+1 < 2^w)
    (nn : ∀ i, 0 ≤ d i) (pos : 0 < ∑ i, d i) :
    ∃ t, ExecWithin w splitAt s t (splitTime n-6) ∧
      Holds t z (splitMask x d) ∧ t.regs 0 = .inl 0 ∧
      ∀ i, (i < z ∨ z+n ≤ i) → (i < q+n ∨ q+n+(4*n+1) ≤ i) → t.mem i = s.mem i := by
  obtain ⟨m,mid,center,v,fr⟩ := medianAt_spec h zero left right values keys sep wide room nn pos
  obtain ⟨t,go,out,ptr,head⟩ := selectSide_spec (w := w) v center sep (by omega)
  refine ⟨t,(mid.seq go).mono ?_,out,ptr,fun i hi hj => (head i hi).trans (fr i hj)⟩
  rw [weightedTime,sort_bound,splitTime]
  omega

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
  obtain ⟨t,go,out,ptr,head⟩ := selectSide_spec (w := w) h center (by omega) (by omega)
  have first := (head 0 (by omega)).trans ((fr 0 (by omega)).trans len)
  refine ⟨t,(mid.seq go).mono ?_,vector_result ptr (by omega) first out⟩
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
