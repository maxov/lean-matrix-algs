import Applications.Discrepancy.Gaussian.Taylor.Sign

/-! After j iterations the flag is the conjunction of the first j
coefficient tests. There is no assumption on the sign of the shift. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Translate
open MatrixDiscrepancy.Gaussian.Exact.Translation
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q i j k : ℕ} {s a t : X} {A : Table n}
    {x : ℚ} {v : Vector G m} {c : Fin m}

def ok (v : Vector G m) (x : ℚ) (j : ℕ) : Bool :=
  decide (∀ i : Fin m, i.val < j → nonnegative (accum v x i.val m) = true)

theorem ok_zero (v : Vector G m) (x : ℚ) : ok v x 0 = true := by simp [ok]

theorem ok_next (v : Vector G m) (x : ℚ) (j : Fin m) :
    ok v x (j.val+1) = (ok v x j.val && nonnegative (accum v x j.val m)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨fun h => ⟨fun i hi => h i (by omega),h j (by omega)⟩,?_⟩
  rintro ⟨f,g⟩ i hi
  by_cases e : i = j
  · exact e.symm ▸ g
  · exact f i (by omega)

theorem ok_end (v : Vector G m) (x : ℚ) : ok v x m = check v x := by
  apply Bool.eq_iff_iff.mpr
  simp [ok,check]

def step : Prog := .seq sum <| .seq (.op (.const 12 (.rational 0))) <|
  .seq sign (.op (.alu .wordAdd 39 ![39,35]))

def rate (m : ℕ) := sumCost m 0+(1+(5+1))

structure Progress (w p q : ℕ) (v : Vector G m) (x : ℚ) (j : ℕ) (s : X) : Prop
    extends Input s w p q v x where
  idx : s.regs 39 = .inl j
  flag : s.regs 40 = .inl (ok v x j).toNat

theorem step_spec (h : Progress w p q v x j s) (lt : j < m) :
    ∃ t, ExecWithin w step s t (rate m) ∧ Progress w p q v x (j+1) t := by
  obtain ⟨a,run,z,f⟩ := sum_spec h.toInput h.idx lt.le
  let b := a.set 12 (.inr 0)
  obtain ⟨u,test,val⟩ := sign_spec (s := b) (b := ok v x j) (z := accum v x j m)
    w ⟨z.1,z.2⟩ rfl ((f.reg 40 (by decide)).trans h.flag)
  have k := Frame.scratch test {40} (by decide)
  have idx : u.regs 39 = .inl j :=
    (k.reg _ (by decide)).trans ((f.reg 39 (by decide)).trans h.idx)
  have one : u.regs 35 = .inl 1 :=
    (k.reg _ (by decide)).trans ((f.reg 35 (by decide)).trans h.one)
  have inc := exec_wordAdd (dst := 39) (w := w) idx one (lt_of_le_of_lt lt h.fit)
  have go : ExecWithin w step s (u.set 39 (.inl (j+1))) (rate m) :=
    (run.within.mono (by unfold sumCost; omega : sumCost m j ≤ sumCost m 0)).seq
      (exec_zero.within.seq (test.seq inc.within))
  have fr := Frame.scratch go {l : Fin 48 | l < 32 ∨ l = 39 ∨ l = 40} (by decide)
  rw [← ok_next v x ⟨j,lt⟩] at val
  exact ⟨_,go,h.toInput.keep fr (by decide),rfl,val⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Translate
