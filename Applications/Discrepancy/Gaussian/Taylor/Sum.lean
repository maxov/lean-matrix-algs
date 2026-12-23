import Applications.Discrepancy.Gaussian.Taylor.Update

/-! One translated coefficient takes exactly m−j terms. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Translate
open MatrixDiscrepancy.Gaussian.Exact.Translation
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q i j k : ℕ} {s a t : X} {A : Table n}
    {x : ℚ} {v : Vector G m} {c : Fin m}

def sum : Prog :=
  .seq (.op (.copy 3 39)) <| .seq (.op (.const 8 (.rational 1))) <|
  .seq (.op (.const 10 (.rational 0))) <| .seq (.op (.const 11 (.rational 0)))
    (.loop (belowLength 3 33) (.seq add advance))

def sumCost (m j : ℕ) := 4+((m-j)*(15+2)+2)

structure Partial (w p q : ℕ) (v : Vector G m) (x : ℚ) (j i : ℕ) (s : X) : Prop
    extends Input s w p q v x where
  order : s.regs 39 = .inl j
  idx : s.regs 3 = .inl i
  wt : s.regs 8 = .inr (weight x j i)
  acc : Pair s 10 11 (accum v x j i)
  le : j ≤ i

theorem sum_spec (h : Input s w p q v x) (order : s.regs 39 = .inl j) (le : j ≤ m) :
    ∃ t, Exec w sum s t (sumCost m j) ∧ Pair t 10 11 (accum v x j m) ∧
      Frame {l : Fin 48 | l < 32} ∅ s t := by
  let a := (((s.set 3 (.inl j)).set 8 (.inr 1)).set 10 (.inr 0)).set 11 (.inr 0)
  have start : Partial w p q v x j j a :=
    ⟨⟨⟨h.len,h.one,h.re,h.im,h.fit,h.realData.keep rfl,h.endFit,h.imagData⟩,h.arg⟩,
      order,rfl,by rw [weight_self]; rfl,by rw [Translation.start]; exact ⟨rfl,rfl⟩,le_rfl⟩
  have step (i : ℕ) (t : X) (g : Partial w p q v x j i t) (lt : i < m) :
      ∃ u, Exec w (.seq add advance) t u 15 ∧ Partial w p q v x j (i+1) u := by
    obtain ⟨b,run,z,f⟩ := add_spec (c := ⟨i,lt⟩) (j := j) g.toInput g.idx g.wt g.acc
    have l := g.toInput.keep f (by decide)
    have j' := (f.reg 39 (by decide)).trans g.order
    obtain ⟨u,go,idx,wt,k⟩ := advance_spec g.le (lt_of_le_of_lt lt h.fit)
      ((f.reg 3 (by decide)).trans g.idx) j' l.one ((f.reg 8 (by decide)).trans g.wt) l.arg
    exact ⟨_,run.seq go,l.keep k (by decide),(k.reg 39 (by decide)).trans j',idx,wt,
      z.keep k (by decide) (by decide),g.le.trans (Nat.le_succ _)⟩
  obtain ⟨t,run,g⟩ := scanFromExact 3 33 h.fit le (Partial w p q v x j)
    (fun _ _ g => ⟨g.idx,g.len⟩) start step
  have e : Exec w sum s t (sumCost m j) := by
    rw [sumCost,show 4 = 1+(1+(1+1)) by decide]
    simp only [Nat.add_assoc]
    exact (exec_copy order (le.trans_lt h.fit)).seq <| exec_one.seq <|
      exec_zero.seq (exec_zero.seq run)
  exact ⟨_,e,g.acc,Frame.scratch e.within _ (by decide)⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Translate
