import Algorithms.Matrix.Order.Moment

/-! A strict threshold mask in the first vector. Reuse the common update kernel and the conditional move for ordered fields. -/
namespace MatrixAlgorithms.Tournament
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n p q z w : ℕ} {s t : D} {xs : List (Fin n)} {x d : Vec n} {a : ℝ}

def side (upper : Bool) (a x : ℝ) : ℝ :=
  if upper then (if a < x then 1 else 0) else (if x < a then 1 else 0)

def strictMask (upper : Bool) : Block :=
  .seq (loadAt 9 10 7 3) <| .seq (.op (.const 8 (.rational 0)))
    (replaceIf (if upper then .test .lt ![19,9] else .test .lt ![9,19]) 8 21)

theorem strictMask_spec {v : ℝ} {i : ℕ} (upper : Bool)
    (key : s.regs 7 = .inl p) (idx : s.regs 3 = .inl i)
    (center : s.regs 19 = .inr a) (unit : s.regs 21 = .inr 1)
    (fit : p+i < 2^w) (data : s.mem (p+i) = .inr v) :
    ∃ t, Exec w (strictMask upper) s t 5 ∧ t.regs 8 = .inr (side upper a v) ∧
      t.regs 3 = .inl i ∧ Keep s t ∧ t.mem = s.mem := by
  have read := exec_loadFieldAt (dst := 9) (tmp := 10) key idx fit data
  let m := ((s.set 10 (.inl (p+i))).set 9 (.inr v)).set 8 (.inr 0)
  have z : m.regs 8 = .inr 0 := by simp [m,Data.set]
  have c : m.regs 19 = .inr a := center
  have val : m.regs 9 = .inr v := rfl
  have o : m.regs 21 = .inr 1 := unit
  have check : ∃ t, Exec w (strictMask upper) s t 5 ∧ t.regs 8 = .inr (side upper a v) := by
    cases upper
    · obtain ⟨t,run,ans,_⟩ := replaceIf_spec z o (lt_eval w val c)
      exact ⟨t,read.seq (exec_zero.seq run),ans⟩
    obtain ⟨t,run,ans,_⟩ := replaceIf_spec z o (lt_eval w c val)
    exact ⟨t,read.seq (exec_zero.seq run),ans⟩
  obtain ⟨t,run,ans⟩ := check
  have fr := Frame.scratch run.within {8,9,10} (by cases upper <;> decide)
  exact ⟨t,run,ans,(fr.reg 3 (by decide)).trans idx,
    fun j hj => fr.reg j ((show ∀ j : Reg, Protected j → j ∉ ({8,9,10} : Set Reg)
      by decide) j hj),fr.mem_eq⟩

def makeMask (upper : Bool) : Block :=
  .seq (.op (.copy 4 17)) <|
  .seq (.op (.const 21 (.rational 1))) (update (strictMask upper))

theorem makeMaskAt_spec (upper : Bool) (h : Vectors x d s z q) (center : s.regs 19 = .inr a)
    (fit : z < 2^w) (size : n < 2^w) (sep : z+n ≤ q) (room : q+n ≤ 2^w) :
    ∃ t, Exec w (makeMask upper) s t (1+(1+(1+(n*10+2)))) ∧
      Holds t z (fun i => side upper a (x i)) ∧ t.regs 0 = .inl 0 ∧ Outside s t z n := by
  let m := (s.set 4 (.inl z)).set 21 (.inr 1)
  have head : Bounds m n := ⟨h.one,h.len⟩
  have left : m.regs 4 = .inl z := rfl
  obtain ⟨t,run,_,out,k,fr⟩ := update_spec (element := strictMask upper) (b := 5)
    (v := fun i => side upper a (x i)) head left size (by omega)
    (by cases upper <;> decide) (by
      intro i u pref
      exact strictMask_spec (i := i.val) upper ((pref.keep 7 (by decide)).trans h.keys)
        pref.idx ((pref.keep 19 (by decide)).trans center) (pref.keep 21 (by decide))
        (by omega) ((pref.rest _ (by omega)).trans (h.data i)))
  exact ⟨t,(exec_copy h.weights (by omega)).seq (exec_one.seq run),out,
    (k 0 (by decide)).trans h.zero,fr⟩

theorem makeMask_spec (upper : Bool) (h : Vectors x d s) (center : s.regs 19 = .inr a)
    (room : n+2+n ≤ 2^w) :
    ∃ t, Exec w (makeMask upper) s t (1+(1+(1+(n*10+2)))) ∧
      Holds t 1 (fun i => side upper a (x i)) ∧ t.regs 0 = .inl 0 ∧ t.mem 0 = s.mem 0 := by
  obtain ⟨t,go,out,ptr,fr⟩ := makeMaskAt_spec upper h center (by omega) (by omega) (by omega) room
  exact ⟨t,go,out,ptr,fr 0 (by omega)⟩

end
end MatrixAlgorithms.Tournament
