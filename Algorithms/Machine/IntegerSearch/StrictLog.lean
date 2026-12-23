module
public import Algorithms.Machine.IntegerSearch.FieldLog
public import Algorithms.Machine.Algebraic.Equality

/-! Compute the first exponent whose power of two strictly exceeds
the input. An equality test handles exact powers of two. -/
@[expose] public section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
    {r w n : ℕ} {s : Data (ordered K) r} {u : Fin 4 ↪ Fin r} {x : K}

def strictLog (u : Fin 4 ↪ Fin r) : Code (ordered K) r :=
  .seq (fieldClog (u 0) (u 1) (u 2) (u 3))
    (.branch (.test .eq ![u 0,u 2]) (.op (.alu .wordAdd (u 3) ![u 3,u 1])) .skip)

theorem strictLog_spec (arg : s.regs (u 0) = .inr x) (one : s.regs (u 1) = .inl 1)
    (above : x < 2^n) (first : ∀ i : ℕ, x < 2^i → n ≤ i) (fit : n < 2^w) :
    ∃ t, ExecWithin w (strictLog u) s t (4*n+6) ∧ t.regs (u 3) = .inl n ∧
      Frame {u 2,u 3} ∅ s t := by
  let k := Nat.clog 2 ⌈x⌉₊
  have le : k ≤ n := Nat.clog_le_of_le_pow (Nat.ceil_le.mpr (by simpa using above.le))
  have ge : x ≤ 2^k := by
    have h := Nat.le_pow_clog Nat.one_lt_two ⌈x⌉₊
    simpa [k] using (Nat.ceil_le (a := x)).mp h
  obtain ⟨t,h,a,b,f⟩ := fieldClog_spec (value := u 2) (count := u 3)
    arg one (le.trans_lt fit) (by simp) (by simp) (by simp)
  have cmp := eq_eval w ((f.reg (u 0) (by simp)).trans arg) b
  have g : Frame {u 2,u 3} ∅ s t := f.mono (by rintro i (rfl|rfl) <;> simp) le_rfl
  change Exec w _ s t (4*k+4) at h
  rcases ge.eq_or_lt with eq|lt
  · have more : k < n := by
      by_contra! bad
      have e := le_antisymm le bad
      exact above.ne (by rw [eq,e])
    have e : n = k+1 := le_antisymm (first _ (by
      rw [eq]; exact pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self k))) more
    have step := exec_wordAdd (dst := u 3) a ((f.reg _ (by simp)).trans one)
      (show k+1 < 2^w by omega)
    refine ⟨_,⟨_,by omega,h.seq (.branch_pos (n := 1)
      (cmp.trans (congrArg some (decide_eq_true eq))) step)⟩,?_,
      g.trans ((Frame.set ..).mono (by simp) le_rfl)⟩
    simp [Data.set,e,k]
  have e : n = k := le_antisymm (first _ lt) le
  exact ⟨_,⟨_,by omega,h.seq (.branch_neg (n := 0)
    (cmp.trans (congrArg some (decide_eq_false lt.ne))) .skip)⟩,by rw [e]; exact a,g⟩

end RAMLib.Algebraic
