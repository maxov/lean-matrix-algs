import RealRAM.FlatControl

namespace RealRAM.Flat
noncomputable section
variable {ext : Bool} {d w : ℕ}

def compile : {d : ℕ} → Code ext d → Text
  | _,.skip => []
  | _,.store b i x => nat i ++ real x ++ [.op (.saveR b)]
  | _,.storeNat b i x => nat i ++ nat x ++ [.op (.saveN b)]
  | _,.seq p q => compile p ++ compile q
  | _,.branch g p q => test g ++ arms (compile p) (compile q)
  | _,.forRange n p => nat n ++ [.op (.enter true)] ++ cycle true (compile p)
  | _,.guardedLoop n g p =>
    nat n ++ [.op (.enter false)] ++ cycle false (guardBody (test g) (compile p))
  | _,.block p => compile p

def Sim (w : ℕ) (p : Code ext d) :=
  ∀ (e : Env d) (s : Memory) (r : Reg), Scope e r → r.flag = false →
    (run p e s).usage.peakNat < 2^w →
    Fragment (compile p) (pack w s,r) (pack w (run p e s).value,r) (3*(run p e s).usage.steps)

theorem counted {body : Code ext (d+1)} (ih : Sim w body) (e : Env d) (s : Memory)
    (r : Reg) (sc : Scope e r) (clear : r.flag = false) (n : ℕ) (_hn : n < 2^w)
    (peak : (iterations (fun i => run body (push i e)) s n).usage.peakNat < 2^w) :
    let t := iterations (fun i => run body (push i e)) s n
    Fragment (cycle true (compile body)) (pack w s,spin true r 0 n)
      (pack w t.value,r) (3*t.usage.steps+2) := by
  dsimp only
  intro p i hp hi h
  let t := iterations (fun j => run body (push j e)) s
  have aux (j : ℕ) (le : j ≤ n) (pk : (t j).usage.peakNat < 2^w) :
      Within p i (pack w s,spin true r 0 n) i
        (pack w (t j).value,spin true r j (n-j)) (3*(t j).usage.steps) := by
    induction j with
    | zero => exact ⟨0,le_rfl,.refl _ _⟩
    | succ j prev =>
      let b := run body (push j e) (t j).value
      change max (t j).usage.peakNat (max b.usage.peakNat (j+1)) < 2^w at pk
      simp only [max_lt_iff] at pk
      have pre := prev (by omega) pk.1
      rw [show n-j = n-(j+1)+1 by omega] at pre
      have env : Scope (push j e) (spin true r j (n-(j+1)+1)) := by
        intro l
        refine Fin.cases ?_ (fun a => ?_) l
        · rfl
        · simpa [spin,push] using sc a
      have f := ih _ _ _ env clear pk.2.1
      have it := advance hp hi h (fun _ => pk.2.2) f
      refine (pre.trans it).mono ?_
      change 3*(t j).usage.steps + (1+3*b.usage.steps+1+1) ≤
        3*((t j).usage.steps+(b.usage.steps+2))
      omega
  have path := aux n le_rfl peak
  rw [Nat.sub_self] at path
  exact path.trans (exhausted hp hi h _ _ _)

theorem guardedSim {body : Code ext d} (ih : Sim w body) (e : Env d) (s : Memory)
    (r : Reg) (sc : Scope e r) (clear : r.flag = false) (g : Test d ext) (n : ℕ)
    (peak : (guarded (g.eval e) (run body e) n s).usage.peakNat < 2^w) :
    let t := guarded (g.eval e) (run body e) n s
    Fragment (cycle false (guardBody (test g) (compile body))) (pack w s,spin false r 0 n)
      (pack w t.value,r) (3*t.usage.steps+2) := by
  dsimp only
  intro p i hp hi h
  induction n generalizing s with
  | zero => exact exhausted hp hi h _ _ _
  | succ n prev =>
    simp only [guarded,Test.eval,Usage.append] at peak ⊢
    cases stop : g.read e s <;> simp only [stop,Bool.false_eq_true,if_false,if_true,max_lt_iff] at peak ⊢
    · have tst := test_spec g e s (spin false r 0 (n+1)) sc peak.1.1.1
      rw [stop] at tst
      have f := ih e s (spin false r 0 (n+1)) sc clear peak.1.2.1
      have work := continueBody _ _ _ _ (spin false r 0 (n+1)) _ _ clear tst f
      have step := advance hp hi h (by simp) work
      have rest := prev (run body e s).value peak.2
      simp only [Test.eval] at rest
      exact (step.trans rest).mono (by omega)
    · have tst := test_spec g e s (spin false r 0 (n+1)) sc peak.1
      rw [stop] at tst
      exact (earlyExit hp hi h clear tst).mono (by omega)

theorem simulation (p : Code ext d) : Sim w p := by
  induction p with
  | skip => intro e s r _ _ _ _ _ _ _ _; exact ⟨0,le_rfl,.refl _ _⟩
  | block p ih => exact fun _ s r _ c => ih emptyEnv s r (fun i => Fin.elim0 i) c
  | store b i x =>
    intro e s r sc c pk
    simp only [run,NatExpr.eval,ScalarExpr.eval,Usage.append,max_lt_iff] at pk ⊢
    have hi := (i.le_peak e s).trans_lt pk.1.1
    refine (((nat_spec i e s r sc pk.1.1).seq (real_spec x e s (N r (i.read e s)) sc pk.1.2)).seq
      (primitive (.saveR b) ?_)).mono (by omega)
    simp [perform,N,R,pk.2,hi,putR]
  | storeNat b i x =>
    intro e s r sc c pk
    simp only [run,NatExpr.eval,Usage.append,max_lt_iff] at pk ⊢
    have hi := (i.le_peak e s).trans_lt pk.1.1
    have hx := (x.le_peak e s).trans_lt pk.1.2
    refine (((nat_spec i e s r sc pk.1.1).seq (nat_spec x e s (N r (i.read e s)) sc pk.1.2)).seq
      (primitive (.saveN b) ?_)).mono (by omega)
    simp [perform,N,pk.2,hi,hx,putN]
  | seq p q ih jh =>
    intro e s r sc c pk
    simp only [run,Usage.append,max_lt_iff,Nat.mul_add] at pk ⊢
    exact (ih e s r sc c pk.1).seq (jh _ _ _ sc c pk.2)
  | branch g p q ih jh =>
    intro e s r sc c pk
    simp only [run,Test.eval,Usage.append,max_lt_iff] at pk ⊢
    apply ((test_spec g e s r sc pk.1.1).seq
      (choose _ _ c (g.read e s) (compile p) (compile q) _ (3 *
        (if g.read e s then run p e s else run q e s).usage.steps) ?_)).mono
    · omega
    split at pk
    next h => simp only [if_pos h]; exact ih _ _ _ sc c pk.2
    next h => simp only [if_neg h]; exact jh _ _ _ sc c pk.2
  | forRange n p ih =>
    intro e s r sc c pk
    simp only [run,NatExpr.eval,Usage.append,max_lt_iff] at pk ⊢
    exact (((nat_spec n e s r sc pk.1.1).seq (spin_enter true _ _ _)).seq
      (counted ih e s r sc c _ ((n.le_peak e s).trans_lt pk.1.1) pk.2)).mono (by omega)
  | guardedLoop n g p ih =>
    intro e s r sc c pk
    simp only [run,NatExpr.eval,Usage.append,max_lt_iff] at pk ⊢
    exact (((nat_spec n e s r sc pk.1.1).seq (spin_enter false _ _ _)).seq
      (guardedSim ih e s r sc c g _ pk.2)).mono (by omega)

end
end RealRAM.Flat
