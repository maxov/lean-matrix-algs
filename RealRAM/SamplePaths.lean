import RealRAM.SampleBounds

namespace RealRAM.Random.Sample
open RandomCode
noncomputable section

theorem charge_walk (u : Usage) (t : Law) (ω : Tape) (i : ℕ) :
    (charge u t).walk ω i =
      (⟨(t.walk ω i).1.value,u.append (t.walk ω i).1.usage⟩,(t.walk ω i).2) := by
  simp [charge,Tree.walk_bind,Tree.walk]

theorem chain_walk (t : Law) (next : Memory → Law) (ω : Tape) (i : ℕ) :
    (chain t next).walk ω i =
      let a := t.walk ω i
      let b := (next a.1.value).walk ω (i+a.2)
      (⟨b.1.value,a.1.usage.append b.1.usage⟩,a.2+b.2) := by
  simp only [chain,Tree.walk_bind,charge_walk]

def writes : Region
  | .nat b => 1 ≤ b ∧ b ≤ 5
  | .scalar _ => False

theorem frameNat (s : Memory) {b : ℕ} (h : 1 ≤ b ∧ b ≤ 5) (v : ℕ) :
    Frame writes s (s.writeNat b 0 v) :=
  (Frame.writeNat s b 0 v).mono (by rintro _ rfl; exact h)

variable {n k : ℕ} {s : Memory}

theorem digit_walk (s : Memory) (ω : Tape) (i : ℕ) :
    (digit.law s).walk ω i =
      (⟨pushDigit s (ω i).toNat,12,max 4 (s.nat 3 0 * 2 + (ω i).toNat)⟩,1) := by
  cases h : ω i <;>
    simp [digit,law,chain_walk,Tree.walk,run,NatExpr.eval,NatExpr.read,NatExpr.cost,
      NatExpr.peak,reg,setReg,Usage.append,Memory.writeNat,pushDigit,h] <;> omega

theorem digits_path (h : Ready n k s) (ω : Tape) (i j : ℕ) :
    let r := (digits j s).walk ω i
    Ready n k r.1.value ∧ Frame writes s r.1.value ∧ r.2 = j ∧ r.1.usage.steps = 18*j ∧
    r.1.value.nat 3 0 < (s.nat 3 0 + 1)*2^j ∧
    r.1.usage.peakNat ≤ max 4 ((s.nat 3 0 + 1)*2^j) := by
  induction j generalizing s i with
  | zero => exact ⟨h,.refl _ _,rfl,rfl,by change s.nat 3 0 < _; simp,Nat.zero_le _⟩
  | succ j ih =>
    let b := (ω i).toNat
    let t := pushDigit s b
    obtain ⟨a,f,d,c,u,p⟩ := ih (h.push b) (i+1)
    have v : (pushDigit s b).nat 3 0 = s.nat 3 0 * 2 + b := by simp [pushDigit,Memory.writeNat]
    have hb : b ≤ 1 := by unfold b; cases ω i <;> decide
    have le : ((pushDigit s b).nat 3 0 + 1)*2^j ≤ (s.nat 3 0 + 1)*2^(j+1) := by
      rw [pow_succ,← mul_assoc,mul_right_comm _ (2^j)]
      exact Nat.mul_le_mul_right _ (by omega)
    have hl : s.nat 3 0 * 2 + b ≤ (s.nat 3 0 + 1)*2^(j+1) :=
      le_trans (by rw [v]; exact le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (by positivity))) le
    have ft : Frame writes s t :=
      (frameNat s (b := 4) (by decide) b).trans (frameNat _ (b := 3) (by decide) _)
    unfold digits
    rw [repeatUntil,ite_eq_right (by change ¬ false = true; decide),charge_walk,chain_walk]
    simp only [digit_walk,charge_walk]
    refine ⟨a,ft.trans f,by rw [Nat.add_comm]; exact congrArg (· + 1) d,?_,u.trans_le le,?_⟩
    · change 4 + (12 + (2 + (Tree.walk ω (i+1) (digits j t)).1.usage.steps)) = _
      rw [c]; omega
    · change max 0 (max (max 4 (s.nat 3 0 * 2 + b)) (max 0
        (Tree.walk ω (i+1) (digits j t)).1.usage.peakNat)) ≤ _
      exact max_le (Nat.zero_le _) (max_le (max_le_max le_rfl hl)
        (max_le (by omega) (p.trans (max_le_max le_rfl le))))

theorem attempt_path (h : Ready n k s) (hn : 0 < n) (ω : Tape) (i : ℕ) :
    let r := (attempt.law s).walk ω i
    Ready n k r.1.value ∧ Frame writes s r.1.value ∧ r.2 = width n ∧
    r.1.usage.steps = expense n ∧ r.1.value.nat 3 0 < 2^width n ∧
    r.1.usage.peakNat ≤ 2*n+5 := by
  let t := s.writeNat 3 0 0
  have ht : Ready n k t := by
    constructor <;> simp [t,Memory.writeNat,h.size,h.bits,h.attempts,h.power]
  obtain ⟨a,f,d,c,u,p⟩ := digits_path ht ω i (width n)
  have vz : t.nat 3 0 = 0 := by simp [t,Memory.writeNat]
  rw [vz,zero_add,one_mul] at u p
  simp only [attempt,law,chain_walk,Tree.walk,charge_walk,zero_add,add_zero]
  change Ready _ _ (Tree.walk ω i (digits (t.nat 1 0) t)).1.value ∧ _
  have eq : (reg 1).read emptyEnv (run (setReg 3 (.lit 0)) emptyEnv s).value = width n := ht.bits
  simp only [NatExpr.eval,eq,ht.bits]
  refine ⟨a,(frameNat s (b := 3) (by decide) _).trans f,d,?_,u,?_⟩
  · change 3 + (3 + (Tree.walk ω i (digits (width n) t)).1.usage.steps) = _
    rw [c]; unfold expense; omega
  · change max 3 (max (max (max 0 (max 1 (t.nat 1 0))) 0)
      (Tree.walk ω i (digits (width n) t)).1.usage.peakNat) ≤ _
    rw [ht.bits]
    have := size n hn
    have := small n hn
    omega

theorem attempts_path (h : Ready n k s) (hn : 0 < n) (hs : s.nat 3 0 ≤ 2^width n)
    (ω : Tape) (i j : ℕ) :
    let r := (attempts j s).walk ω i
    Ready n k r.1.value ∧ Frame writes s r.1.value ∧ r.2 ≤ j * width n ∧
    r.1.usage.steps ≤ j * (8 + expense n) ∧ r.1.value.nat 3 0 ≤ 2^width n ∧
    r.1.usage.peakNat ≤ 2*n+5 := by
  induction j generalizing s i with
  | zero => exact ⟨h,.refl _ _,Nat.zero_le _,Nat.zero_le _,hs,Nat.zero_le _⟩
  | succ j ih =>
    have bound := size n hn
    have pk : (accepted.eval emptyEnv s).usage.peakNat ≤ 2*n+5 := by
      simp only [Test.eval,accepted,Test.peak,reg,NatExpr.peak,NatExpr.read,h.size]
      omega
    unfold attempts
    simp only [repeatUntil]
    split
    · exact ⟨h,.refl _ _,Nat.zero_le _,show 6 ≤ _ by rw [Nat.succ_mul]; omega,hs,
        max_le pk (Nat.zero_le _)⟩
    simp only [charge_walk,chain_walk]
    obtain ⟨a,f,d,c,u,p⟩ := attempt_path h hn ω i
    let b := (attempt.law s).walk ω i
    obtain ⟨a',f',d',c',u',p'⟩ := ih a u.le (i+b.2)
    refine ⟨a',f.trans f',?_,?_,u',max_le (max_le pk (Nat.zero_le _))
      (max_le p (max_le (Nat.zero_le _) p'))⟩
    · rw [Nat.succ_mul,add_comm (j * width n)]
      exact Nat.add_le_add d.le d'
    · change 6 + (b.1.usage.steps + (2 + (Tree.walk ω (i+b.2)
        (attempts j b.1.value)).1.usage.steps)) ≤ _
      change (Tree.walk ω (i+b.2) (attempts j b.1.value)).1.usage.steps ≤ _ at c'
      rw [Nat.succ_mul,c]
      omega

def cap (n k : ℕ) := 33 + 22*width n + k*(8 + expense n)

set_option maxHeartbeats 600000 in
theorem paths (hn : 0 < n) (hs : s.nat 0 0 = n) (hk : s.nat 0 1 = k) (ω : Tape) (i : ℕ) :
    let r := sampler.execute s ω i
    Frame writes s r.result.value ∧ (∀ y, decode r.result.value = some y → y < n) ∧
    r.bits ≤ k*width n ∧ r.result.usage.steps ≤ cap n k ∧ r.result.usage.peakNat ≤ max k (2*n+5) := by
  let t := run setup emptyEnv s
  obtain ⟨h,v,c,p⟩ := prepared n k hn s hs hk
  have fs : Frame writes s t.value := (Code.frame setup emptyEnv s).mono (by
    simp [setup,setReg,double,Code.writes,Region.union]
    simp [writes])
  obtain ⟨a,f,d,u,l,q⟩ := attempts_path h hn (v.le.trans (size n hn).1) ω i k
  let b := (attempts k t.value).walk ω i
  have fg : Frame writes b.1.value (run status emptyEnv b.1.value).value :=
    (Code.frame status emptyEnv _).mono (by
      simp [status,Code.writes,setReg,Region.union]
      simp [writes])
  have pk : (run status emptyEnv b.1.value).usage.peakNat ≤ 2*n+5 := by
    have h0 : b.1.value.nat 0 0 = n := a.size
    have l0 : b.1.value.nat 3 0 ≤ 2^width n := l
    have := size n hn
    simp only [status,run,Test.eval,Test.peak,accepted,reg,setReg,NatExpr.peak,NatExpr.eval,
      NatExpr.read,Usage.append,h0]
    split <;> dsimp <;> omega
  simp only [execute,sampler,rawSampler,law,chain_walk,Tree.walk,charge_walk,NatExpr.eval,
    NatExpr.read,NatExpr.peak,h.attempts,add_zero,zero_add]
  refine ⟨(fs.trans f).trans fg,?_,d,?_,?_⟩
  · intro y hy
    change decode (run status emptyEnv b.1.value).value = _ at hy
    have ee : b.1.value.nat 0 0 = n := a.size
    rw [(status_spec _).1,ee] at hy
    split at hy
    · cases Option.some.inj hy; assumption
    contradiction
  · change t.usage.steps + (3 + b.1.usage.steps) + (run status emptyEnv b.1.value).usage.steps ≤ _
    rw [c,(status_spec _).2]
    change b.1.usage.steps ≤ _ at u
    unfold cap
    omega
  · change max (max t.usage.peakNat (max (max (max 1 (max 0 k)) 0) b.1.usage.peakNat))
      (run status emptyEnv b.1.value).usage.peakNat ≤ _
    change b.1.usage.peakNat ≤ _ at q
    change t.usage.peakNat ≤ _ at p
    omega

end
end RealRAM.Random.Sample
