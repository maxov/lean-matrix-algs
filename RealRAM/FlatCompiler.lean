import RealRAM.FlatControl

namespace RealRAM.Flat
noncomputable section
variable {ext : Bool} {d w : ℕ}

def compile : {d : ℕ} → Code ext d → Block
  | _,.skip => .skip
  | _,.store b i x => .seq (.seq (nat i) (real x)) (.op (.saveR b))
  | _,.storeNat b i x => .seq (.seq (nat i) (nat x)) (.op (.saveN b))
  | _,.seq p q => .seq (compile p) (compile q)
  | _,.branch g p q => .seq (test g) (arms (compile p) (compile q))
  | _,.forRange n p => .seq (.seq (nat n) (.op (.enter true)))
      (cycle true (.seq (compile p) (.op (.advance true))))
  | _,.guardedLoop n g p =>
    .seq (.seq (nat n) (.op (.enter false))) (cycle false (guardBody (test g) (compile p)))
  | _,.block p => compile p

def Sim (w : ℕ) (p : Code ext d) :=
  ∀ (e : Env d) (s : Memory) (r : Reg), Scope e r → r.flag = false →
    (run p e s).usage.peakNat < 2^w →
    Fragment (compile p) (pack w s,r) (pack w (run p e s).value,r) (3*(run p e s).usage.steps)

theorem counted {body : Code ext (d+1)} (ih : Sim w body) (e : Env d) (s : Memory)
    (r : Reg) (sc : Scope e r) (clear : r.flag = false) (n : ℕ) (_hn : n < 2^w)
    (peak : (iterations (fun i => run body (push i e)) s n).usage.peakNat < 2^w) :
    let t := iterations (fun i => run body (push i e)) s n
    Fragment (cycle true (.seq (compile body) (.op (.advance true)))) (pack w s,spin true r 0 n)
      (pack w t.value,r) (3*t.usage.steps+2) := by
  dsimp only
  let t := iterations (fun j => run body (push j e)) s
  let loop := cycle true (.seq (compile body) (.op (.advance true)))
  have aux (j : ℕ) (le : j ≤ n) (pk : (t j).usage.peakNat < 2^w)
      (k : ℕ) (suffix : Fragment loop (pack w (t j).value,spin true r j (n-j))
        (pack w (t n).value,r) k) :
      Fragment loop (pack w s,spin true r 0 n) (pack w (t n).value,r)
        (3*(t j).usage.steps+k) := by
    induction j generalizing k with
    | zero => simpa [t,iterations] using suffix
    | succ j prev =>
      let b := run body (push j e) (t j).value
      change max (t j).usage.peakNat (max b.usage.peakNat (j+1)) < 2^w at pk
      simp only [max_lt_iff] at pk
      have env : Scope (push j e) (spin true r j (n-(j+1)+1)) := by
        intro l
        refine Fin.cases ?_ (fun a => ?_) l
        · rfl
        · simpa [spin,push] using sc a
      have f := ih _ _ _ env clear pk.2.1
      have inc : Fragment (.op (.advance true))
          (pack w b.value,spin true r j (n-(j+1)+1))
          (pack w b.value,spin true r (j+1) (n-(j+1))) 1 := by
        apply primitive
        simp [spin,perform,pk.2.2]
      have step := advance (by rfl) (f.seq inc) suffix
      rw [show n-(j+1)+1 = n-j by omega] at step
      refine (prev (by omega) pk.1 _ step).mono ?_
      change 3*(t j).usage.steps + (3*b.usage.steps+1+k+2) ≤
        3*((t j).usage.steps+(b.usage.steps+2))+k
      omega
  apply aux n le_rfl peak 2
  rw [Nat.sub_self]
  exact exhausted _ _ _ _ _

theorem guardedSim {body : Code ext d} (ih : Sim w body) (e : Env d) (s : Memory)
    (r : Reg) (sc : Scope e r) (clear : r.flag = false) (g : Test d ext) (n : ℕ)
    (peak : (guarded (g.eval e) (run body e) n s).usage.peakNat < 2^w) :
    let t := guarded (g.eval e) (run body e) n s
    Fragment (cycle false (guardBody (test g) (compile body))) (pack w s,spin false r 0 n)
      (pack w t.value,r) (3*t.usage.steps+2) := by
  dsimp only
  induction n generalizing s with
  | zero => exact exhausted _ _ _ _ _
  | succ n prev =>
    simp only [guarded,Test.eval,Usage.append] at peak ⊢
    cases stop : g.read e s <;> simp only [stop,Bool.false_eq_true,ite_false,ite_true,max_lt_iff] at peak ⊢
    · have tst := test_spec g e s (spin false r 0 (n+1)) sc peak.1.1.1
      rw [stop] at tst
      have f := ih e s (spin false r 0 (n+1)) sc clear peak.1.2.1
      have work := continueBody clear tst f
      have rest := prev (run body e s).value peak.2
      simp only [Test.eval] at rest
      exact (advance (by rfl) work rest).mono (by omega)
    · have tst := test_spec g e s (spin false r 0 (n+1)) sc peak.1
      rw [stop] at tst
      have hp : 0 < g.cost := by cases g <;> simp [Test.cost]
      exact (earlyExit clear tst).mono (by omega)

theorem simulation (p : Code ext d) : Sim w p := by
  induction p with
  | skip => intro e s r _ _ _; exact Cslib.Program.ExecWithin.skip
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
    next h => simp only [ite_eq_left h]; exact ih _ _ _ sc c pk.2
    next h => simp only [ite_eq_right h]; exact jh _ _ _ sc c pk.2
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
