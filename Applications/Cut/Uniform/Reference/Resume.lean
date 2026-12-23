import Applications.Cut.Uniform.Reference.Playing

/-! Decrement the live counter exactly on weight updates. Pricing
for the next turn is skipped once the last label has been used. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open RAMLib RAMLib.Algebraic RAMLib.Online.Flat
variable {n m k q w p N : ℕ} {b : Board n m (Fin q) (Fin k)}
    {s : Data 25} {y : Exit 25} {σ : Active b}

def resume (n m k p : ℕ) : CPU 25 :=
  .seq (.seq (.op (.alu .wordSub 8 ![8,24])) (.op (.const 0 (.word 0)))) <|
  .branch (belowLength 0 8)
    (.seq (reprice n m k p) (.op (.const 0 (.word 0)))) .skip

theorem Advanced.resume (h : Advanced p w y b σ) (safe : Safe b (N+1) σ.val)
    (wide : ticketWidth n ≤ w) (key : y.1 = .inl σ.val.labels.length)
    (fit : σ.val.labels.length < 2^w) :
    ∃ a t, Cslib.GenericRAM.ExecWithin w (Board.resume n m k p) y.2 t
      (repriceTime n m k+4) ∧ Playing p w b N a t := by
  obtain ⟨u,ok,held,ret,d,flag,len⟩ := h
  let a := b.after σ u
  have next : Safe b N a := fun out run => safe _ (ok.1 N out run)
  have sub := exec_wordSub (dst := 8) (ret.symm.trans key) flag fit
    (show d ≤ σ.val.labels.length from len.symm ▸ Nat.le_add_left ..)
  have eq : σ.val.labels.length - d = a.labels.length := by rw [len,Nat.add_sub_cancel]
  rw [eq] at sub
  have small : a.labels.length < 2^w := eq ▸ (Nat.sub_le _ d).trans_lt fit
  let z := (y.2.set 8 (.inl a.labels.length)).set 0 (.inl 0)
  have first := sub.seq (exec_word (dst := 0) (Nat.two_pow_pos w))
  have pos : Position p w z b a := held.keep rfl rfl (fun _ _ => rfl)
  have guard := wordLt_eval (s := z) (idx := 0) (len := 8) (Nat.two_pow_pos w) small rfl rfl
  by_cases live : a.labels ≠ []
  · have yes := List.length_pos_iff.mpr live
    obtain ⟨x,⟨j,hj,go⟩,pending,kx⟩ := Position.reprice (σ := ⟨a,live⟩) pos wide rfl small
    let t := x.2.set 0 (.inl 0)
    have ready : Pending p w (t.regs 8,t) b ⟨a,live⟩ := pending.restore rfl rfl rfl
    exact ⟨a,t,⟨1+1+(j+1+1),by omega,first.seq (.branch_pos (by simpa [yes] using guard)
      (go.seq (exec_word (Nat.two_pow_pos w))))⟩,ready.held,rfl,pending.ret.symm.trans kx,
      small,next,fun _ => ready⟩
  have no := not_not.mp live
  exact ⟨a,z,⟨1+1+(0+2),by omega,first.seq (.branch_neg (by simpa [z,no] using guard) .skip)⟩,
    pos,rfl,rfl,small,next,fun h => (h no).elim⟩

end UniformCut.RAM.Numerical.Board
