import MatrixAlgorithms.Banked.FreivaldsTrial

namespace RealRAM.Freivalds
open Random Random.Sample RandomCode Matrix
noncomputable section

def check := Bilinear.denseAt 5 1 3 ;; Bilinear.denseAt 0 3 4 ;;
  Bilinear.denseAt 6 1 7 ;; compareRows
def trial := generate.seq (.embed check)
def rejected : Test 0 := .eq (reg 3) (.lit 1)
def rounds := repeatUntil (rejected.eval emptyEnv) trial.law
def program : RandomCode false := .seq (.embed (setReg 3 (.lit 0)))
  (.loop (.load 0 (.lit 2)) rejected trial)
def price (n : ℕ) := 3 + n*(3+(3+n*17)+2)
def work (n : ℕ) := 6 + 21*n + (price n + (price n + (price n + (3+n*11))))

variable {a : Input} {s : Memory}

theorem check_spec (h : Data a s) (hs : flag s = 0) (x : Vec a.n) (hx : Holds 1 x s) :
    Hoare check (· = s) (fun t => Data a t ∧ flag t ≤ 1 ∧
      (flag t = 0 ↔ (a.A * a.B) *ᵥ x = a.C *ᵥ x))
      (price a.n + (price a.n + (price a.n + (3+a.n*11)))) := by
  apply (Bilinear.denseAt_spec (wgt := 5) (src := 1) (o := 3) (by decide) (by decide)
    a.B x s h.size h.cols h.B hx).bind
  rintro t ⟨f,y⟩
  have ht := h.keep f (by decide)
  apply (Bilinear.denseAt_spec (wgt := 0) (src := 3) (o := 4) (by decide) (by decide)
    a.A (a.B *ᵥ x) t ht.size ht.cols ht.A y).bind
  rintro u ⟨g,z⟩
  have hu := ht.keep g (by decide)
  apply (Bilinear.denseAt_spec (wgt := 6) (src := 1) (o := 7) (by decide) (by decide)
    a.C x u hu.size hu.cols hu.C
    (g.keep (by decide) (f.keep (by decide) hx))).bind
  rintro v ⟨l,w⟩
  rw [← mulVec_mulVec]
  exact comparison (hu.keep l (by decide)) (by unfold flag; rw [l.nat,g.nat,f.nat]; exact hs)
    _ _ (l.keep (by decide) z) w

theorem trial_path (h : Data a s) (hs : flag s = 0) (ω : Tape) (i : ℕ) :
    let r := (trial.law s).walk ω i
    let v := vector a.n (fun j => ω (i+j))
    Data a r.1.value ∧ flag r.1.value ≤ 1 ∧
    (flag r.1.value = 0 ↔ (a.A * a.B) *ᵥ v = a.C *ᵥ v) ∧
    r.2 = a.n ∧ r.1.usage.steps ≤ work a.n := by
  obtain ⟨g,v,f,d,c⟩ := generate_path h ω i
  obtain ⟨⟨ht,l,e⟩,tm⟩ := check_spec g (f.trans hs) _ v _ rfl
  simp only [trial,law,chain_walk,Tree.walk,add_zero,Usage.append,c]
  exact ⟨ht,l,e,d,Nat.add_le_add le_rfl tm⟩

theorem paths (h : Data a s) (hs : flag s ≤ 1)
    (ω : Tape) (i k : ℕ) :
    let r := (rounds k s).walk ω i
    Data a r.1.value ∧ flag r.1.value ≤ 1 ∧
    (flag s = 0 → a.A * a.B = a.C → flag r.1.value = 0) ∧
    r.2 ≤ k*a.n ∧ r.1.usage.steps ≤ k*(7+work a.n) := by
  induction k generalizing s i with
  | zero => exact ⟨h,hs,fun e _ => e,Nat.zero_le _,Nat.zero_le _⟩
  | succ k ih =>
    unfold rounds
    rw [repeatUntil]
    have eq : (rejected.eval emptyEnv s).value = decide (flag s = 1) := rfl
    simp only [eq,decide_eq_true_eq]
    split
    next e =>
      exact ⟨h,hs,fun x => by omega,Nat.zero_le _,show 5 ≤ _ by rw [Nat.succ_mul]; omega⟩
    next e =>
      have z : flag s = 0 := by omega
      let t := (trial.law s).walk ω i
      obtain ⟨g,l,ok,d,c⟩ := trial_path h z ω i
      obtain ⟨g',l',ok',d',c'⟩ := ih g l (i+t.2)
      simp only [charge_walk,chain_walk]
      refine ⟨g',l',fun _ p => ok' (ok.mpr (by rw [p])) p,?_,?_⟩
      · rw [Nat.succ_mul,add_comm (k*a.n)]
        exact Nat.add_le_add d.le d'
      · change 5 + (t.1.usage.steps + (2 + (Tree.walk ω (i+t.2)
          (rounds k t.1.value)).1.usage.steps)) ≤ _
        change t.1.usage.steps ≤ _ at c
        change (Tree.walk ω (i+t.2) (rounds k t.1.value)).1.usage.steps ≤ _ at c'
        rw [Nat.succ_mul]
        omega

theorem measured (h : Data a s) (ω : Tape) (i : ℕ) :
    let r := program.execute s ω i
    Data a r.result.value ∧ flag r.result.value ≤ 1 ∧
    (a.A * a.B = a.C → flag r.result.value = 0) ∧
    r.bits ≤ a.k*a.n ∧ r.result.usage.steps ≤ 6 + a.k*(7+work a.n) := by
  let t := s.writeNat 3 0 0
  have ht : Data a t := h.nat (by decide) _
  have z : flag t = 0 := by simp [t,flag,Memory.writeNat]
  obtain ⟨g,l,p,d,c⟩ := paths ht (by omega) ω i a.k
  simp only [execute,program,law,chain_walk,Tree.walk,charge_walk,zero_add,add_zero,
    NatExpr.eval,NatExpr.read]
  have count : (run (setReg 3 (.lit 0)) emptyEnv s).value.nat 0 2 = a.k := ht.count
  rw [count]
  refine ⟨g,l,p z,d,?_⟩
  change 3 + (3 + (Tree.walk ω i (rounds a.k t)).1.usage.steps) ≤ _
  omega

open Classical in
theorem rounds_sound (ne : a.A * a.B ≠ a.C) (h : Data a s) (hs : flag s ≤ 1) (k : ℕ) :
    (rounds k s).prob (fun r _ => flag r.value = 0) ≤ (1/2)^k := by
  induction k generalizing s with
  | zero => simp [rounds,repeatUntil,Tree.prob,Tree.expect]; split <;> norm_num
  | succ k ih =>
    unfold rounds Tree.prob
    rw [repeatUntil]
    have eq : (rejected.eval emptyEnv s).value = decide (flag s = 1) := rfl
    simp only [eq,decide_eq_true_eq]
    split
    next e => simp [Tree.expect,e]
    next e =>
      have z : flag s = 0 := by omega
      have half := one_sided (a.A*a.B) a.C ne (trial.law s) (fun t => flag t = 0) (by
        intro ω hω
        simpa using (trial_path h z ω 0).2.2.1.mp hω)
      rw [pow_succ]
      apply le_trans _ (mul_le_mul_of_nonneg_left half (by positivity))
      rw [charge_pay,chain,Tree.expectation_bind]
      unfold Tree.prob
      have scale := (trial.law s).linear (fun _ _ => 0)
        (fun r _ => @ite ℝ (flag r.value = 0) (propDecidable _) 1 0) ((1/2)^k)
      simp only [Tree.const,zero_add] at scale
      refine le_trans ?_ scale.le
      apply Tree.mono_on
      intro r i hr
      obtain ⟨ω,hw⟩ := hr.tape
      have hh := trial_path h z ω 0
      simp only [hw] at hh
      simp only [charge_pay]
      by_cases ok : flag r.value = 0
      · rw [ite_eq_left ok,mul_one]
        exact ih hh.1 hh.2.1
      · have no : flag r.value = 1 := by have := hh.2.1; omega
        rw [ite_eq_right ok,mul_zero]
        cases k with
        | zero => simp [repeatUntil,Tree.expect,no]
        | succ k =>
          rw [repeatUntil,ite_eq_left (show (rejected.eval emptyEnv r.value).value = true from
            decide_eq_true no)]
          simp [Tree.expect,no]

theorem sound (h : Data a s) (ne : a.A * a.B ≠ a.C) :
    (program.law s).prob (fun r _ => flag r.value = 0) ≤ (1/2)^a.k := by
  simp only [program,Tree.prob,chain,Tree.bind,law,charge_pay,NatExpr.eval,NatExpr.read]
  have ht : Data a (run (setReg 3 (.lit 0)) emptyEnv s).value := h.nat (b := 3) (by decide) 0
  rw [ht.count]
  exact rounds_sound ne ht (by change flag (s.writeNat 3 0 0) ≤ 1; simp [flag,Memory.writeNat]) a.k

end
end RealRAM.Freivalds
