import Algorithms.Laplacian.Sampling.Quantile.Bucket.Linear

/-! A variable-cost version of the quantile array loop. Register 8
holds each output and survives as the next iteration's cursor. -/
namespace GraphAlgorithms.Quantile.Machine.Bucket
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {n w p : ℕ} {s : D}

theorem fill {element : Block} {out : Fin n → ℕ} {total : ℝ} (cursor bill : ℕ → ℕ)
    (valid : ∀ i, out i < 2^w) (h : Bounds s n)
    (dst : s.regs 4 = .inl p) (sum : s.regs 7 = .inr total) (fit : n < 2^w)
    (room : p+n ≤ 2^w) (init : s.regs 8 = .inl (cursor 0))
    (advance : ∀ j : Fin n, cursor (j.val+1) = out j)
    (step : ∀ (j : Fin n) d, State s p (fun i => .inl (out i)) (fun _ => total) j.val d →
      d.regs 8 = .inl (cursor j.val) →
      ∃ e b, ExecWithin w element d e b ∧ e.regs 8 = .inl (out j) ∧
        e.regs 7 = .inr total ∧ e.regs 3 = .inl j.val ∧ Kept d e ∧ e.mem = d.mem ∧
        b+5+bill j.val ≤ bill (j.val+1)) :
    ∃ t, ExecWithin w (update element) s t (bill n+3) ∧
      (∀ i : Fin n, t.mem (p+i.val) = .inl (out i)) ∧ t.regs 7 = .inr total ∧
      Kept s t ∧ Outside s t p n := by
  let I (i : ℕ) (d : D) := State s p (fun j => .inl (out j)) (fun _ => total) i d ∧
    d.regs 8 = .inl (cursor i)
  have first : I 0 (s.set 3 (.inl 0)) :=
    ⟨⟨fun j hj => Function.update_of_ne hj.1 _ _,rfl,sum,fun j hj => by omega,fun _ _ => rfl⟩,init⟩
  let body : Block := .seq element (.seq (storeAt 8 10 4 3) (.op (.alu .wordAdd 3 ![3,1])))
  have next (i d) (hd : I i d) (hi : i < n) :
      ∃ t b, ExecWithin w body d t b ∧ I (i+1) t ∧ b+2+bill i ≤ bill (i+1) := by
    let j : Fin n := ⟨i,hi⟩
    obtain ⟨e,b,run,val,tot,idx,keep,mem,le⟩ := step j d hd.1 hd.2
    have saved : Kept s e := fun x hx => (keep x hx).trans (hd.1.keep x hx)
    have base := (saved 4 (by decide)).trans dst
    have one := (saved 1 (by decide)).trans h.one
    have store := exec_storeAt (src := 8) (tmp := 10) base idx (by omega : p+j.val < 2^w)
      (by decide) (by rw [val]; exact decide_eq_true (valid j))
    rw [val] at store
    let a := (e.set 10 (.inl (p+i))).write (p+i) (.inl (out j))
    have inc := exec_wordAdd (x := a) (a := 3) (b := 1) (dst := 3) (u := i) (v := 1)
      (by exact idx) (by exact one) (by omega : i+1 < 2^w)
    refine ⟨_,_,run.seq (store.seq inc).within,⟨⟨?_,rfl,tot,?_,?_⟩,?_⟩,le⟩
    · intro x hx
      have ne : x ≠ 10 := by rintro rfl; revert hx; decide
      simp [a,Data.write,Data.set,hx.1,ne,saved x hx]
    · intro k hk
      by_cases eq : k = j
      · subst k; simp [a,Data.set,Data.write,j]
      have diff : k.val ≠ i := fun e => eq (Fin.ext e)
      simp [a,Data.write,Data.set,Function.update_of_ne (show p+k.val ≠ p+i by omega),mem,
        hd.1.done k (by omega)]
    · intro k hk
      simp [a,Data.write,Data.set,show k ≠ p+i by omega,mem,hd.1.rest k (by omega)]
    change e.regs 8 = .inl (cursor (j.val+1))
    rw [advance,val]
  have loop (r i : ℕ) (eq : i+r = n) (d : D) (hd : I i d) :
      ∃ t b, ExecWithin w (.loop (belowLength 3 2) body) d t b ∧ I n t ∧
        b + bill i ≤ bill n + 2 := by
    induction r generalizing i d with
    | zero =>
      rw [Nat.add_zero] at eq
      subst i
      have test := wordLt_eval fit fit hd.1.idx ((hd.1.keep 2 (by decide)).trans h.len)
      exact ⟨_,_,.loop_exit (test.trans (by simp)),hd,by omega⟩
    | succ r ih =>
      have hi : i < n := by omega
      have test := wordLt_eval (hi.trans fit) fit hd.1.idx ((hd.1.keep 2 (by decide)).trans h.len)
      obtain ⟨e,b,run,he,le⟩ := next i d hd hi
      obtain ⟨t,c,tail,ht,cost⟩ := ih (i+1) (by omega) e he
      exact ⟨_,_,.loop_iter (test.trans (by simp [hi])) run tail,ht,by omega⟩
  obtain ⟨t,b,run,ht,cost⟩ := loop n 0 (by simp) _ first
  exact ⟨_,((exec_word (Nat.two_pow_pos w)).within.seq run).mono (by omega),
    fun i => ht.1.done i i.isLt,ht.1.value,ht.1.keep,ht.1.rest⟩

end
end GraphAlgorithms.Quantile.Machine.Bucket
