import MatrixAlgorithms.MatrixOperator
import MatrixAlgorithms.OperatorCall

/-! A query buffer may be replaced between calls. The price of writing
a new query belongs to its producer. See `twoQueries` for a paid copy. -/
namespace MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib Kernel
noncomputable section
variable {m n p q u w : ℕ} {a : Cells} {s t : D} {code : Block}
    {A : Vec n →ₗ[ℝ] Vec m} {cost : Vec n → ℕ}

/-- No materialization is needed for a stored matrix. The persistent
state records the addresses and the width constraints for future calls. -/
structure Ready (a : Cells) (m n p q u w : ℕ) (s : D) : Prop extends Header s m where
  cols : s.regs 16 = .inl n
  matrix : s.regs 17 = .inl p
  source : s.regs 18 = .inl q
  dest : s.regs 19 = .inl u
  space : Space w m n p q u a
  sep : p+a.length ≤ q
  data : OutputsSlice s.mem p a

theorem Ready.keep (h : Ready a m n p q u w s) (regs : Preserves s t)
    (memory : ∀ i < q, t.mem i = s.mem i) : Ready a m n p q u w t :=
  ⟨h.toHeader.keep regs,(regs 16 (by decide)).trans h.cols,(regs 17 (by decide)).trans h.matrix,
    (regs 18 (by decide)).trans h.source,(regs 19 (by decide)).trans h.dest,h.space,h.sep,
    keepSlice h.data (fun i hi => memory _ (by have := h.sep; omega))⟩

theorem Ready.replace (h : Ready a m n p q u w s)
    (frame : Frame (M := real) ∅ (Set.Ico q (q+n)) s t) : Ready a m n p q u w t :=
  h.keep (fun i _ => frame.reg i (by simp)) (fun i hi => frame.mem i (by simp; omega))

/-- Consistency of the input predicate even after an arbitrary history.
This existence theorem does not implement or charge a producer. -/
theorem Ready.put (h : Ready a m n p q u w s) (x : Vec n) :
    ∃ t, Frame (M := real) ∅ (Set.Ico q (q+n)) s t ∧ Ready a m n p q u w t ∧ Holds t q x := by
  let t : D := {s with mem := fun i =>
    if hi : i ∈ Set.Ico q (q+n) then .inr (x ⟨i-q,by simp at hi; omega⟩) else s.mem i}
  have frame : Frame (M := real) ∅ (Set.Ico q (q+n)) s t :=
    ⟨fun _ _ => rfl, fun i hi => dite_eq_right hi⟩
  refine ⟨t,frame,h.replace frame,?_⟩
  intro i
  simp [t]

theorem Implements.query (op : Implements code a A cost) (p q u : ℕ) :
    Realizes (invoke code 16 17 18 19)
      (fun w x s => Ready a m n p q u w s ∧ Holds s q x)
      (fun w y t => Ready a m n p q u w t ∧ Holds t u y)
      A (fun x => 4+cost x) (fun s t => Preserves s t ∧ Outside s t u m) := by
  rintro w x s ⟨h,vec⟩
  obtain ⟨t,run,_,out,keep,rest⟩ := op.invoke_spec h.toHeader h.cols h.matrix h.source h.dest
    (by decide) (by decide) (by decide) h.space h.data vec
  exact ⟨t,run,⟨h.keep keep (fun i hi => rest _ (by have := h.space.vec; omega)),out⟩,keep,rest⟩

theorem Implements.query_writes (op : Implements code a A cost)
    (h : Ready a m n p q u w s) {x : Vec n} (vec : Holds s q x) :
    Writes w (invoke code 16 17 18 19) s u m := by
  obtain ⟨_,_,safe,_⟩ := op.invoke_spec h.toHeader h.cols h.matrix h.source h.dest
    (by decide) (by decide) (by decide) h.space h.data vec
  exact safe

/-- A one-coordinate regression with arbitrary data and a live neighbour. -/
example (d x y : ℝ) :
    let s := ((((((initial [.inl 1,.inr d,.inr x,.inr y]).set 1 (.inl 1)).set 14
      (.inl 1)).set 16 (.inl 0)).set 17 (.inl 2)).set 18 (.inl 4))
    ∃ t, ExecWithin (M := real) 8 (twice diag) s t 49 ∧ t.mem 2 = .inr (d*x) ∧
      t.mem 3 = .inr y ∧ t.mem 4 = .inr (d*(d*x)) := by
  intro s
  have h : Header s 1 := ⟨rfl,rfl,rfl⟩
  have data : OutputsSlice s.mem 0 (vectorEnc.encode (List.ofFn (![d] : Vec 1))) :=
    vector_slice.mpr ⟨rfl, fun i => by fin_cases i; rfl⟩
  have vec : Holds s 2 (![x] : Vec 1) := fun i => by fin_cases i; rfl
  obtain ⟨t,run,out,request,_,_,frame⟩ := twoQueries (diagonal_map ![d]) h
    (show s.regs 16 = .inl 0 from rfl) (show s.regs 17 = .inl 2 from rfl)
    (show s.regs 18 = .inl 4 from rfl)
    (w := 8) ⟨by rw [vector_length]; decide,by decide,by decide⟩
    (by rw [vector_length]) data vec
  refine ⟨t,run,?_,frame.mem 3 (by decide),?_⟩
  · simpa [Matrix.mulVec_diagonal] using request 0
  · simpa [Matrix.mulVec_diagonal] using out 0

end
end MatrixAlgorithms.Operator
