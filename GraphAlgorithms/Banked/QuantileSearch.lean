import GraphAlgorithms.Banked.QuantileScan

/-! Binary search over cumulative sums. Registers 12 and 13 contain
inclusive bounds. A target on a boundary goes to the bin on its right. -/
namespace GraphAlgorithms.Quantile
open RealRAM
noncomputable section

def lo : NatExpr 2 true := .load 12 (.lit 0)
def hi : NatExpr 2 true := .load 13 (.lit 0)
def mid : NatExpr 2 true := .quot (.add lo hi) (.lit 2)
def next : NatExpr 2 true := .add mid (.lit 1)
def below (b : Bool) : Test 2 true :=
  .below (.mul (.load (if b then 11 else 10) (.index 1)) (.load 12 count)) (.load 12 next)
def bisect (b : Bool) : Extended 2 :=
  .branch (below b) (.storeNat 13 (.lit 0) mid) (.storeNat 12 (.lit 0) next)

def search (b : Bool) : Extended 1 :=
  .storeNat 12 (.lit 0) (.lit 0) ;;
  .storeNat 13 (.lit 0) (.sub count (.lit 1)) ;;
  .forRange bits (bisect b)

variable {a : Input} {b : Bool} {s : Memory}

theorem Table.write (h : Table a b s) (c j v : ℕ) (ne : c ≠ 8) :
    Table a b (s.writeNat c j v) :=
  ⟨by simp [Memory.writeNat,Ne.symm ne,h.size],
   by simp [Memory.writeNat,Ne.symm ne,h.depth],h.tickets,h.cumulative⟩

structure Window (a : Input) (b : Bool) (i : Fin a.n) (p : ℕ) (s : Memory) : Prop where
  table : Table a b s
  left : s.nat 12 0 ≤ (a.pick b i).val
  right : (a.pick b i).val ≤ s.nat 13 0
  stop : s.nat 13 0 < a.n
  width : s.nat 13 0 + 1 ≤ s.nat 12 0 + 2^(height a.n - p)

theorem half (i : Fin a.n) (p : ℕ) (hp : p < height a.n) (h : Window a b i p s) :
    let r := run (bisect b) (push p (push i.val emptyEnv)) s
    Window a b i (p+1) r.value ∧ r.usage.steps ≤ 29 ∧ r.usage.peakNat ≤ peak a.n := by
  let j := (a.pick b i).val
  let m := (s.nat 12 0 + s.nat 13 0)/2
  have hm : m + 1 ≤ a.n := by
    unfold m
    have := h.left
    have := h.right
    have := h.stop
    omega
  let e := push p (push i.val emptyEnv)
  have test : (below b).read e s = decide (j ≤ m) := by
    change decide (s.scalar (if b then 11 else 10) i.val * s.scalar 12 (s.nat 8 0) <
      s.scalar 12 (m+1)) = _
    rw [h.table.tickets i,h.table.size,h.table.cumulative _ le_rfl,h.table.cumulative _ hm]
    exact decide_eq_decide.mpr (cut _ (a.positive b) (a.pick_spec b i) m)
  have wid := h.width
  rw [show height a.n-p = height a.n-(p+1)+1 by omega,pow_succ] at wid
  have l : s.nat 12 0 ≤ j := h.left
  have r : j ≤ s.nat 13 0 := h.right
  have t := h.stop
  have pk : (below b).peak e s ≤ peak a.n := by
    have bi : (if b then 11 else 10 : ℕ) ≤ 11 := by split <;> decide
    simp only [below,Test.peak,ScalarExpr.peak,count,next,mid,lo,hi,NatExpr.peak,
      NatExpr.read,h.table.size,peak]
    have e₁ : e 1 = i.val := rfl
    omega
  have mp : next.peak e s ≤ peak a.n := by
    simp only [next,mid,lo,hi,NatExpr.peak,NatExpr.read,peak]
    omega
  have md : mid.peak e s ≤ peak a.n := by
    simp only [mid,lo,hi,NatExpr.peak,NatExpr.read,peak]
    omega
  unfold e at test
  simp only [bisect,Code.run,Test.eval,test,Usage.append]
  by_cases lt : j ≤ m
  · rw [ite_eq_left (decide_eq_true lt)]
    refine ⟨?_,?_,?_⟩
    · change Window a b i _ (s.writeNat 13 0 m)
      refine ⟨h.table.write _ _ _ (by decide),l,lt,hm,?_⟩
      change m + 1 ≤ s.nat 12 0 + _
      unfold m at *
      omega
    · change 27 ≤ 29; decide
    · change max (max ((below b).peak e s) 0) (max (max 0 (mid.peak e s)) 13) ≤ _
      unfold peak at *; omega
  · rw [ite_eq_right (by simpa using lt : ¬decide (j ≤ m) = true)]
    refine ⟨?_,?_,?_⟩
    · change Window a b i _ (s.writeNat 12 0 (m+1))
      refine ⟨h.table.write _ _ _ (by decide),Nat.lt_of_not_le lt,r,t,?_⟩
      change s.nat 13 0 + 1 ≤ m+1 + _
      unfold m at *
      omega
    · exact le_rfl
    · change max (max ((below b).peak e s) 0) (max (max 0 (next.peak e s)) 12) ≤ _
      unfold peak at *; omega

theorem search_spec (i : Fin a.n) (h : Table a b s) :
    let r := run (search b) (push i.val emptyEnv) s
    r.value.nat 12 0 = (a.pick b i).val ∧ r.usage.steps ≤ 12 + height a.n * 31 ∧
    r.usage.peakNat ≤ peak a.n := by
  let z := (s.writeNat 12 0 0).writeNat 13 0 (s.nat 8 0 - 1)
  have init : bits.read (push i.val emptyEnv) z = height a.n ∧
      bits.peak (push i.val emptyEnv) z ≤ peak a.n ∧ Window a b i 0 z := by
    refine ⟨h.depth,?_,(h.write 12 0 0 (by decide)).write _ _ _ (by decide),Nat.zero_le _,?_,?_,?_⟩
    · change max 1 (max 8 (s.nat 8 1)) ≤ _
      rw [h.depth]; unfold peak; omega
    · change _ ≤ s.nat 8 0 - 1
      rw [h.size]; omega
    · change s.nat 8 0 - 1 < a.n
      rw [h.size]; have := i.isLt; omega
    · change s.nat 8 0 - 1 + 1 ≤ 0 + 2^(height a.n - 0)
      rw [h.size,Nat.sub_add_cancel (Nat.zero_lt_of_lt i.isLt),zero_add]
      exact Nat.le_pow_clog (by decide) _
  obtain ⟨win,tm,pk⟩ := Triple.measuredLoop (bisect b) (push i.val emptyEnv) z bits
    (height a.n) 29 (peak a.n) (Window a b i) init (fun p hp _ w => half i p hp w)
  let f := run (Code.forRange bits (bisect b)) (push i.val emptyEnv) z
  change f.value.nat 12 0 = _ ∧ 3 + (6 + f.usage.steps) ≤ _ ∧
    max 12 (max (max (max 0 (max (max 0 (max 8 (s.nat 8 0))) 1)) 13) f.usage.peakNat) ≤ _
  have wd : f.value.nat 13 0 + 1 ≤ f.value.nat 12 0 + 1 := by simpa [f] using win.width
  have left : f.value.nat 12 0 ≤ _ := win.left
  have right : _ ≤ f.value.nat 13 0 := win.right
  change f.usage.steps ≤ 3 + height a.n * 31 at tm
  change f.usage.peakNat ≤ peak a.n at pk
  rw [h.size]
  unfold peak at *
  exact ⟨by omega,by omega,by omega⟩

end
end GraphAlgorithms.Quantile
