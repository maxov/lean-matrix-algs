import RealRAM.FlatTransfer
import RealRAM.Sampler

namespace RealRAM.Flat
open Random RandomCode Random.Sample
noncomputable section
variable {ext : Bool} {w : ℕ}

def random : RandomCode ext → Text
  | .embed p => compile p
  | .bit b i => nat i ++ [.op (.draw b)]
  | .seq p q => random p ++ random q
  | .branch g p q => test g ++ arms (random p) (random q)
  | .loop n g p =>
    nat n ++ [.op (.enter false)] ++ cycle false (guardBody (test g) (random p))

def consume (r : Reg) (d : ℕ) := {r with cursor := r.cursor + d}

def RandomSim (w : ℕ) (p : RandomCode ext) :=
  ∀ (s : Memory) (r : Reg), r.flag = false →
    let t := (p.law s).walk r.tape r.cursor
    t.1.usage.peakNat < 2^w →
    Fragment (random p) (pack w s,r) (pack w t.1.value,consume r t.2) (3*t.1.usage.steps)

theorem randomLoop {body : RandomCode ext} (ih : RandomSim w body) (s : Memory)
    (r : Reg) (clear : r.flag = false) (g : Test 0 ext) (n : ℕ) :
    let t := (repeatUntil (g.eval emptyEnv) body.law n s).walk r.tape r.cursor
    t.1.usage.peakNat < 2^w →
    Fragment (cycle false (guardBody (test g) (random body))) (pack w s,spin false r 0 n)
      (pack w t.1.value,consume r t.2) (3*t.1.usage.steps+2) := by
  dsimp only
  intro peak p i hp hi h
  induction n generalizing s r with
  | zero => exact exhausted hp hi h _ _ _
  | succ n prev =>
    rw [repeatUntil] at peak ⊢
    cases stop : (g.eval emptyEnv s).value <;>
      simp only [stop,Bool.false_eq_true,if_false,if_true,Tree.walk,charge_walk,
        chain_walk,Usage.append,max_lt_iff] at peak ⊢
    · let a := (body.law s).walk r.tape r.cursor
      have tst := test_spec g emptyEnv s (spin false r 0 (n+1)) (fun l => Fin.elim0 l) peak.1.1
      change g.read emptyEnv s = false at stop
      rw [stop] at tst
      have f := ih s (spin false r 0 (n+1)) clear peak.2.1
      have work := continueBody (r' := spin false (consume r a.2) 0 (n+1))
        _ _ _ _ (spin false r 0 (n+1)) _ _ clear tst f
      have runBody := advance hp hi h (by simp) work
      have rest := prev a.1.value (consume r a.2) clear peak.2.2.2
      have path := runBody.trans rest
      have eq (b : ℕ) : consume (consume r a.2) b = consume r (a.2+b) := by
        simp [consume,add_assoc]
      rw [eq] at path
      refine path.mono ?_
      simp only [consume,spin,Test.eval,a]
      omega
    · have tst := test_spec g emptyEnv s (spin false r 0 (n+1)) (fun l => Fin.elim0 l) peak.1
      change g.read emptyEnv s = true at stop
      rw [stop] at tst
      exact (earlyExit hp hi h clear tst).mono (by simp [Test.eval]; omega)

theorem random_simulation (p : RandomCode ext) : RandomSim w p := by
  induction p with
  | embed p =>
    intro s r c
    exact simulation p emptyEnv s r (fun i => Fin.elim0 i) c
  | bit b a =>
    intro s r c
    have h : ((bit b a).law s).walk r.tape r.cursor =
        (⟨s.writeNat b (a.read emptyEnv s) (r.tape r.cursor).toNat,a.cost+2,
          max (a.peak emptyEnv s) (max b (r.tape r.cursor).toNat)⟩,1) := by
      cases e : r.tape r.cursor <;> simp [law,Tree.walk,e,Usage.append,NatExpr.eval]
    rw [h]
    simp only [max_lt_iff]
    intro peak
    have hi := (a.le_peak emptyEnv s).trans_lt peak.1
    refine ((nat_spec a emptyEnv s r (fun i => Fin.elim0 i) peak.1).seq
      (primitive (.draw b) ?_)).mono (by omega)
    simp [perform,N,consume,peak.2.1,peak.2.2,hi,putN]
  | seq p q ih jh =>
    intro s r c
    simp only [law,chain_walk,Usage.append,max_lt_iff,random,Nat.mul_add]
    intro pk
    let a := (p.law s).walk r.tape r.cursor
    have f := ih s r c pk.1
    have g := jh a.1.value (consume r a.2) c pk.2
    have path := f.seq g
    simpa only [consume,add_assoc,a] using path
  | branch t p q ih jh =>
    intro s r c
    simp only [law,charge_walk,Usage.append,max_lt_iff,random]
    intro pk
    have testOk := test_spec t emptyEnv s r (fun i => Fin.elim0 i) pk.1.1
    cases e : t.read emptyEnv s <;> simp only [Test.eval,e,Bool.false_eq_true,if_false,if_true] at pk testOk ⊢
    · exact (testOk.seq (choose _ _ c false _ _ _ _ (jh s r c pk.2))).mono (by omega)
    · exact (testOk.seq (choose _ _ c true _ _ _ _ (ih s r c pk.2))).mono (by omega)
  | loop n g p ih =>
    intro s r c
    simp only [law,charge_walk,Usage.append,max_lt_iff,random,NatExpr.eval]
    intro pk
    exact (((nat_spec n emptyEnv s r (fun i => Fin.elim0 i) pk.1.1).seq
      (spin_enter false _ _ _)).seq (randomLoop ih s r c g _ pk.2)).mono (by omega)

end
end RealRAM.Flat
