import Applications.Cut.Nonuniform.Digits.List

/-! Start at the first unused cell and emit at most three copies per digit.
An empty list advances no addresses and leaves memory untouched. -/
namespace SC.Digits
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open SC.MeshRAM (slots)

variable {w p a k i : ℕ} {s b t : Scores.State} {z q : ℚ}

structure Wrote (s t : Scores.State) (p : ℕ) (l : List ℚ) : Prop where
  ptr : t.regs 13 = .inl (p+l.length)
  cell : ∀ i (hi : i < l.length), t.mem (p+i) = .inr l[i]
  other : ∀ j, j < p ∨ p+l.length ≤ j → t.mem j = s.mem j

theorem Wrote.nil (ptr : s.regs 13 = .inl p) : Wrote s s p [] :=
  ⟨ptr,by simp,fun _ _ => rfl⟩

theorem Wrote.join {l m : List ℚ} (h : Wrote s b p l) (g : Wrote b t (p+l.length) m) :
    Wrote s t p (l++m) := by
  refine ⟨by simpa [Nat.add_assoc] using g.ptr,?_,?_⟩
  · intro j hj
    rw [List.length_append] at hj
    by_cases lt : j < l.length
    · rw [g.other _ (by omega),h.cell j lt,List.getElem_append_left lt]
    · have le := not_lt.mp lt
      rw [List.getElem_append_right le]
      exact (congrArg t.mem (show p+j = p+l.length+(j-l.length) by omega)).trans
        (g.cell _ (by omega))
  · intro j hj
    rw [List.length_append] at hj
    exact (g.other _ (by omega)).trans (h.other _ (by omega))

theorem Wrote.before {l : List ℚ} (h : Wrote b t p l) (eq : b.mem = s.mem) : Wrote s t p l :=
  ⟨h.ptr,h.cell,fun i hi => (h.other i hi).trans (congrFun eq _)⟩

def emitOne : Block :=
  .seq (.op (.store 13 16)) <| .seq (.op (.alu .wordAdd 13 ![13,1]))
    (.op (.alu .sub 21 ![21,27]))

def emit : Block := .loop (.test .lt ![15,21]) emitOne

structure Output (s : Scores.State) (p : ℕ) (z : ℚ) : Prop where
  ptr : s.regs 13 = .inl p
  inc : s.regs 1 = .inl 1
  zero : s.regs 15 = .inr 0
  unit : s.regs 27 = .inr 1
  val : s.regs 16 = .inr z

theorem emitOne_spec (h : Output s p z) (idx : s.regs 21 = .inr ((i+1 : ℕ) : ℚ))
    (fit : p+1 < 2^w) :
    ∃ d, Exec w emitOne s d 3 ∧ Output d (p+1) z ∧ d.regs 21 = .inr (i : ℚ) ∧
      Wrote s d p [z] := by
  have put := Exec.store (x := s) (k := w) (addr := 13) (src := 16) (a := p)
    (by simp [address,h.ptr,show p < 2^w by omega]) (by simp [admissible,h.val])
  refine ⟨_,thenDo 2 put <| thenDo 1 (exec_wordAdd (u := p) (v := 1)
    (by exact h.ptr) (by exact h.inc) fit)
    (exec_sub (x := ((i+1 : ℕ) : ℚ)) (y := 1) (by exact idx) (by exact h.unit)),
    ⟨rfl,h.inc,h.zero,h.unit,h.val⟩,by simp [Data.set],rfl,?_,?_⟩
  · intro j hj
    obtain rfl : j = 0 := by simpa using hj
    simp [Data.set,Data.write,h.val]
  · intro j hj
    simp only [List.length_singleton] at hj
    exact Function.update_of_ne (show j ≠ p by omega) _ _

theorem emit_spec (h : Output s p z) (idx : s.regs 21 = .inr (i : ℚ))
    (fit : p+i < 2^w) :
    ∃ d, Exec w emit s d (5*i+2) ∧ Wrote s d p (List.replicate i z) := by
  induction i generalizing p s with
  | zero =>
    exact ⟨s,.loop_exit ((lt_eval w h.zero idx).trans (by simp)),Wrote.nil h.ptr⟩
  | succ i ih =>
    obtain ⟨b,step,live,next,out⟩ := emitOne_spec h idx (show p+1 < 2^w by omega)
    obtain ⟨d,tail,all⟩ := ih live next (by omega)
    have test := (lt_eval w h.zero idx).trans (show _ = some true by simp only [decide_eq_true (show (0 : ℚ) < ((i+1 : ℕ) : ℚ) by positivity)])
    rw [show 5*(i+1)+2 = 3+(5*i+2)+2 by omega,List.replicate_succ]
    exact ⟨_,.loop_iter test step tail,out.join all⟩

end SC.Digits
