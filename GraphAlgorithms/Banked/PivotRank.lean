import GraphAlgorithms.PivotPool
import GraphAlgorithms.Banked.QuantileRAM

/-! A uniform index from one real tape cell. The fuel is the pool size.
The branch guard ends the search in logarithmically many attempts. -/
namespace GraphAlgorithms.Elim.Pool
open RealRAM
noncomputable section
open MeasureTheory

def count : NatExpr 0 true := .load 20 (.lit 0)
def low : NatExpr 0 true := .load 12 (.lit 0)
def high : NatExpr 0 true := .load 13 (.lit 0)
def mid : NatExpr 0 true := .quot (.add low high) (.lit 2)
def next : NatExpr 0 true := .add mid (.lit 1)
def test : Test 0 true := .below (.mul (.load 18 (.lit 0)) (.cast count)) (.cast next)
def stop : Test 0 true := .eq low high
def half : Extended 0 := .branch test (.storeNat 13 (.lit 0) mid) (.storeNat 12 (.lit 0) next)
def loop : Extended 0 := .guardedLoop count stop half
def rank : Extended 0 := .storeNat 12 (.lit 0) (.lit 0) ;;
  .storeNat 13 (.lit 0) (.sub count (.lit 1)) ;; loop

def peak (n : ℕ) := max 20 (2*n+1)

variable {n : ℕ} {u : ℝ} {s : Memory}

structure Window (n : ℕ) (u : ℝ) (h : ℕ) (s : Memory) : Prop where
  size : s.nat 20 0 = n
  tape : s.scalar 18 0 = u
  left : s.nat 12 0 ≤ index n u
  right : index n u ≤ s.nat 13 0
  bounded : s.nat 13 0 < n
  width : s.nat 13 0 + 1 ≤ s.nat 12 0 + 2^h

theorem halve {h : ℕ} (w : Window n u (h+1) s) :
    let r := run half emptyEnv s
    Window n u h r.value ∧ r.usage.steps ≤ 29 ∧ r.usage.peakNat ≤ peak n := by
  let m := (s.nat 12 0 + s.nat 13 0)/2
  have cmp : test.read emptyEnv s = decide (index n u < m+1) := by
    change decide (s.scalar 18 0 * (s.nat 20 0 : ℝ) < ((m+1 : ℕ) : ℝ)) = _
    rw [w.size,w.tape]
    exact decide_eq_decide.mpr (Nat.floor_lt' (by omega : m+1 ≠ 0)).symm
  have wd := w.width
  rw [pow_succ] at wd
  have a := w.left
  have b := w.right
  have c := w.bounded
  simp only [half,Code.run,Test.eval,cmp,Usage.append]
  by_cases lt : index n u < m+1
  · rw [ite_eq_left (decide_eq_true lt)]
    refine ⟨?_,?_,?_⟩
    · change Window n u h (s.writeNat 13 0 m)
      refine ⟨w.size,w.tape,a,Nat.le_of_lt_succ lt,?_,?_⟩
      · change m < n; unfold m; omega
      · change m+1 ≤ s.nat 12 0 + _; unfold m; omega
    · change 27 ≤ 29; decide
    · simp [test,next,mid,low,high,count,Test.peak,ScalarExpr.peak,NatExpr.peak,
        NatExpr.read,NatExpr.eval,peak,w.size]
      omega
  rw [ite_eq_right (by simpa using lt : ¬decide (index n u < m+1) = true)]
  refine ⟨?_,le_rfl,?_⟩
  · change Window n u h (s.writeNat 12 0 (m+1))
    refine ⟨w.size,w.tape,not_lt.mp lt,b,c,?_⟩
    change s.nat 13 0 + 1 ≤ m+1+_
    unfold m; omega
  simp [test,next,mid,low,high,count,Test.peak,ScalarExpr.peak,NatExpr.peak,
    NatExpr.read,NatExpr.eval,peak,w.size]
  omega

def go := guarded (stop.eval emptyEnv) (half.run emptyEnv)

theorem go_spec (h fuel : ℕ) (hf : h ≤ fuel) (w : Window n u h s) :
    (go fuel s).value.nat 12 0 = index n u ∧
    (go fuel s).usage.steps ≤ 6 + 37*h ∧ (go fuel s).usage.peakNat ≤ peak n := by
  induction fuel generalizing h s with
  | zero =>
    have a := w.left
    have b := w.right
    have c := w.width
    rw [Nat.eq_zero_of_le_zero hf,pow_zero] at c
    exact ⟨show s.nat 12 0 = _ by omega,Nat.zero_le _,Nat.zero_le _⟩
  | succ fuel ih =>
    have a := w.left
    have b := w.right
    have c := w.bounded
    have pk : (stop.eval emptyEnv s).usage.peakNat ≤ peak n := by
      change max (max 0 (max 12 (s.nat 12 0))) (max 0 (max 13 (s.nat 13 0))) ≤ _
      unfold peak; omega
    rw [go,guarded]
    by_cases e : s.nat 12 0 = s.nat 13 0
    · rw [ite_eq_left (show (stop.eval emptyEnv s).value = true from decide_eq_true e)]
      exact ⟨show s.nat 12 0 = _ by omega,show 6 ≤ _ by omega,max_le pk (Nat.zero_le _)⟩
    rw [ite_eq_right (show ¬ (stop.eval emptyEnv s).value = true from fun he => e (of_decide_eq_true he))]
    cases h with
    | zero => have d := w.width; rw [pow_zero] at d; omega
    | succ h =>
      obtain ⟨w',tm,p⟩ := halve w
      obtain ⟨eq,le,q⟩ := ih h (by omega) w'
      let r := run half emptyEnv s
      change (go fuel r.value).value.nat 12 0 = _ ∧
        6 + (r.usage.steps + 2) + (go fuel r.value).usage.steps ≤ _ ∧
        max (max (max (stop.eval emptyEnv s).usage.peakNat 0) (max r.usage.peakNat 0))
          (go fuel r.value).usage.peakNat ≤ _
      refine ⟨eq,?_,max_le (max_le (max_le pk (Nat.zero_le _)) (max_le p (Nat.zero_le _))) q⟩
      exact (Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_right tm 2) 6) le).trans
        (by omega)

theorem rank_spec (sn : s.nat 20 0 = n) (su : s.scalar 18 0 = u) (hn : 0 < n)
    (hu : u ∈ Set.Ico 0 1) :
    let r := run rank emptyEnv s
    r.value.nat 12 0 = index n u ∧ r.usage.steps ≤ 18 + 37 * Nat.clog 2 n ∧
    r.usage.peakNat ≤ peak n := by
  let z := (s.writeNat 12 0 0).writeNat 13 0 (s.nat 20 0 - 1)
  have bound := index_lt hn hu
  have w : Window n u (Nat.clog 2 n) z := by
    refine ⟨sn,su,Nat.zero_le _,?_,?_,?_⟩
    · change _ ≤ s.nat 20 0 - 1; omega
    · change s.nat 20 0 - 1 < n; omega
    change s.nat 20 0 - 1 + 1 ≤ 0 + _
    rw [sn,Nat.sub_add_cancel hn,zero_add]
    exact Nat.le_pow_clog (by decide) _
  have fuel : Nat.clog 2 n ≤ s.nat 20 0 := by
    rw [sn,Nat.clog_le_iff_le_pow (by decide)]
    exact (Nat.lt_two_pow_self).le
  obtain ⟨eq,tm,pk⟩ := go_spec _ _ fuel w
  refine ⟨eq,?_,?_⟩
  · change 3 + (6 + (3 + (go (s.nat 20 0) z).usage.steps)) ≤ _
    omega
  change max 12 (max (max (max 0 (max (max 0 (max 20 (s.nat 20 0))) 1)) 13)
    (max (max (max 0 (max 20 (s.nat 20 0))) 0) (go (s.nat 20 0) z).usage.peakNat)) ≤ _
  unfold peak at *; omega

end
end GraphAlgorithms.Elim.Pool
