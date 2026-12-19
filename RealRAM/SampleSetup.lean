import RealRAM.Amplification

namespace RealRAM.Random.Sample
noncomputable section

def reg (b : ℕ) : NatExpr 0 := .load b (.lit 0)
def setReg (b : ℕ) (x : NatExpr 0) : Program := .storeNat b (.lit 0) x
def enough : Test 0 := .lt (.sub (reg 0) (.lit 1)) (reg 2)
def double : Program := setReg 1 (.add (reg 1) (.lit 1)) ;; setReg 2 (.mul (reg 2) (.lit 2))
def setup : Program := setReg 1 (.lit 0) ;; setReg 2 (.lit 1) ;;
  setReg 3 (reg 0) ;; .guardedLoop (reg 0) enough double

def width (n : ℕ) := Nat.clog 2 n

theorem size (n : ℕ) (hn : 0 < n) : n ≤ 2^width n ∧ 2^width n < 2*n := by
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  cases e : width n with
  | zero => simp; omega
  | succ b =>
    have h := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp
      (show b < Nat.clog 2 n by change b < width n; omega)
    rw [pow_succ]
    omega

theorem small (n : ℕ) (hn : 0 < n) : width n < n := by
  by_contra! h
  have g := (Nat.clog_le_iff_le_pow (by decide : 1 < 2) (x := n) (y := n-1)).mpr
    (by have : n-1 < 2^(n-1) := Nat.lt_two_pow_self; omega)
  unfold width at h
  omega

def runSetup := guarded (enough.eval emptyEnv) (run double emptyEnv)

structure Ready (n k : ℕ) (s : Memory) : Prop where
  size : s.nat 0 0 = n
  attempts : s.nat 0 1 = k
  bits : s.nat 1 0 = width n
  power : s.nat 2 0 = 2^width n

theorem doubling (n k : ℕ) (hn : 0 < n) (fuel i : ℕ)
    (s : Memory) (h : s.nat 0 0 = n) (hk : s.nat 0 1 = k)
    (hi : s.nat 1 0 = i) (hp : s.nat 2 0 = 2^i) (hs : s.nat 3 0 = n)
    (le : i ≤ width n) (lt : width n < i + fuel) :
    let r := runSetup fuel s
    Ready n k r.value ∧ r.value.nat 3 0 = n ∧
    r.usage.steps = 22 * (width n - i) + 8 ∧ r.usage.peakNat ≤ 2*n + 3 := by
  induction fuel generalizing i s with
  | zero => omega
  | succ fuel ih =>
    have pow := size n hn
    have stop : enough.read emptyEnv s = decide (width n ≤ i) := by
      change decide (s.nat 0 0 - 1 < s.nat 2 0) = _
      rw [h,hp,width]
      apply decide_eq_decide.mpr
      rw [Nat.clog_le_iff_le_pow (by decide)]
      omega
    have peak : enough.peak emptyEnv s ≤ 2*n + 3 := by
      have bound := Nat.pow_le_pow_right (by decide : 0 < 2) le
      simp only [enough,Test.peak,reg,NatExpr.peak,NatExpr.read,h,hp]
      omega
    change Ready _ _ (guarded _ _ (fuel+1) s).value ∧ _
    unfold runSetup
    simp only [guarded,Test.eval,stop,decide_eq_true_eq]
    split
    next eq =>
      have e : i = width n := by omega
      rw [e] at hi hp ⊢
      exact ⟨⟨h,hk,hi,hp⟩,hs,by simp [Usage.append,enough,Test.cost,NatExpr.cost,reg],
        max_le peak (Nat.zero_le _)⟩
    next ne =>
      let t := (s.writeNat 1 0 (i+1)).writeNat 2 0 (2^i*2)
      have et : (run double emptyEnv s).value = t := by
        simp [double,setReg,reg,run,NatExpr.eval,NatExpr.read,hi,t,Memory.writeNat,hp]
      have hpow : 2^i < n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by
        change i < width n; omega)
      have hsmall := small n hn
      have pk : (run double emptyEnv s).usage.peakNat ≤ 2*n+3 := by
        simp [double,setReg,reg,run,NatExpr.eval,NatExpr.read,NatExpr.peak,Usage.append,
          Memory.writeNat,hi,hp]; omega
      obtain ⟨a,b,c,d⟩ := ih (i+1) t (by simp [t,Memory.writeNat,h])
        (by simp [t,Memory.writeNat,hk]) (by simp [t,Memory.writeNat])
        (by simp [t,Memory.writeNat,pow_succ]) (by simp [t,Memory.writeNat,hs])
        (by omega) (by omega)
      rw [et]
      refine ⟨a,b,?_,max_le (max_le (max_le peak (Nat.zero_le _)) (max_le pk (Nat.zero_le _))) d⟩
      change 22 + (runSetup fuel t).usage.steps = _
      omega

theorem prepared (n k : ℕ) (hn : 0 < n) (s : Memory) (h : s.nat 0 0 = n) (hk : s.nat 0 1 = k) :
    let r := run setup emptyEnv s
    Ready n k r.value ∧ r.value.nat 3 0 = n ∧
    r.usage.steps = 21 + 22 * width n ∧ r.usage.peakNat ≤ 2*n + 3 := by
  let t := ((s.writeNat 1 0 0).writeNat 2 0 1).writeNat 3 0 n
  obtain ⟨a,b,c,d⟩ := doubling n k hn n 0 t (by simp [t,Memory.writeNat,h])
    (by simp [t,Memory.writeNat,hk]) (by simp [t,Memory.writeNat])
    (by simp [t,Memory.writeNat]) (by simp [t,Memory.writeNat]) (Nat.zero_le _) (by simpa using small n hn)
  simp only [setup,run,setReg,reg,NatExpr.eval,NatExpr.read,NatExpr.cost,NatExpr.peak,Usage.append]
  simp only [Memory.writeNat,Function.update_of_ne (by decide : 0 ≠ (1:ℕ)),
    Function.update_of_ne (by decide : 0 ≠ (2:ℕ)),Function.update_of_ne (by decide : 0 ≠ (3:ℕ)),h]
  refine ⟨a,b,?_,?_⟩
  · change 3 + (3 + (4 + (3 + (runSetup n t).usage.steps))) = _
    omega
  · change max 1 (max 2 (max (max (max 0 (max 0 (max 0 n))) 3)
      (max (max (max 0 (max 0 n)) 0) (runSetup n t).usage.peakNat))) ≤ _
    omega

end
end RealRAM.Random.Sample
