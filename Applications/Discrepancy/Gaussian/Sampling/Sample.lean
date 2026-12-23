import Applications.Discrepancy.Gaussian.Sampling.Layout

/-! One full sample from its grid index. The original matrix and
every previously written value lie below the first writable address. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Sampling
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k : ℕ} {s a t : X} {A : Table n} {x : ℚ} {c : Fin (n+1)}

def sample : Prog :=
  .seq (.op (.alu .toField 45 ![44])) <| .seq shift (.seq call det)

def sampleCost (n : ℕ) := 1+(shiftCost n+(7+(1+(1+loopCost n))))

theorem sample_spec (g : Header s n) (fit : endPtr n < 2^w) (mat : Stored s w 2 (imag n) A)
    (idx : s.regs 44 = .inl c.val) :
    ∃ t, ExecWithin w sample s t (sampleCost n) ∧ Pair t 26 27 (samples A)[c.val] ∧
      Header t n ∧ t.regs 44 = .inl c.val ∧ ∀ j, j < start n → t.mem j = s.mem j := by
  have sp := space fit
  have limit : n+1 < 2^w := by
    unfold endPtr dstIm dstRe srcIm start at fit
    omega
  let a := s.set 45 (.inr c.val)
  have ga : Header a n := ⟨g.dim,g.len,g.size,g.one,g.re,g.im,g.realPtr,g.imagPtr,
    g.a,g.b,g.c,g.d,g.ret,g.grid⟩
  have low : work n ≤ start n := by
    unfold start imagBase secondHead realBase first
    omega
  have left : 2+n*n ≤ start n := by unfold work imag at low; omega
  obtain ⟨b,form,out,h,rest⟩ := shift_spec (x := c.val) ga.dim ga.size ga.one ga.re ga.im ga.a ga.b
    rfl (mat.keep rfl) left low sp.ordered (sp.high.trans_lt sp.fit)
  obtain ⟨u,prep,args,save,mem⟩ := call_spec (ga.keep h) fit
  obtain ⟨t,run,z,f⟩ := det_spec sp args (out.keep mem)
  have hi : High a t := fun i he =>
    (f.reg i (not_lt.mpr he)).trans ((save i he).trans (h i he))
  refine ⟨_,(exec_toField idx (c.isLt.trans limit)).within.seq
      (form.within.seq (prep.within.seq run)),?_,ga.keep hi,(hi 44 (by decide)).trans idx,?_⟩
  · simpa only [samples,Vector.getElem_ofFn,Fin.eta,materialize_eq] using z
  · intro j hj
    exact (f.mem j (fun l => hj.not_ge l.1)).trans ((congrFun mem _).trans (rest j hj))

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Sampling
