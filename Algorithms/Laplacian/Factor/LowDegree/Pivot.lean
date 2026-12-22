import Algorithms.Laplacian.Factor.LowDegree.Propose

/-! Charge the analytical retry allowance at entry. The machine erases
exactly one index, after its proposal passes the live degree test. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section
variable {n M q H B pc u c l : ℕ} {x : Arena (n+1) M} {s : D}
    {V : Finset (Fin (n+1))} {a : Store (n+1)} {L : Bag (n+1)}
    {v : Fin (q+1) → Fin (n+1)} {src : Source} {δ : ℝ}
    {program : Flat.Program 24} {score : Score (Flat.Exit 24)}

def beginPick : Block := .seq read (.seq (.op (.copy 10 0)) (.op (.copy 11 1)))
def pivot : Flat.Block 24 := .seq (.cpu beginPick) (.seq reject (.cpu remove))

def retryLoss (l : ℕ) := (1/2:ℝ)^l

theorem pivot_spec (h : Header x s) (pool : Pool.Machine.Stored V v x.pool s)
    (rows : Rows ((n+1)*M) x.rows L s) (ledger : Counters x V a L s)
    (radix : ReadyRadix src x s) (off : base x+(n+1)+2 = x.pool) (fit : x.high < 2^src.width)
    (hq : q+1 ≤ n) (le : a.edges.length ≤ M) (hist : L.length ≤ (n+1)*M)
    (wide : 2*(q+1) ≤ 2^src.bits) (loss : (↑(q+1:ℕ):ℝ)/(↑(2^src.bits:ℕ):ℝ) ≤ δ)
    (allow : 2 ≤ l) (place : Flat.Placed src program pc pivot)
    (f : Fin (q+1) → ℝ) (done : ∀ i ∈ choices V a v, ∀ z, Pick x V v s i z →
      Tally (Flat.step src program) score (pc+pivot.size,z) H B δ
        (u+(l*unit src+18)) (c+l) (f i)) :
    Tally (Flat.step src program) score (pc,s) H B δ u c
      (Budget.conditional (choices V a v) f + retryLoss l * score.risk) := by
  have eq := x.layout
  let y := (((s.set 5 (.inl (x.pool-1))).set 5 (.inl (2^src.bits))).set 10 (.inl 0)).set 11 (.inl 1)
  have run : Exec src.width beginPick s y 4 :=
    thenDo 2 (thenDo 1 (exec_wordSub pool.base h.one (by omega) (by omega))
      (exec_read (a := x.pool-1) (v := .inl (2^src.bits)) rfl (by exact radix)
        (by omega) (decide_eq_true src.fits))) <|
    thenDo 1 (exec_copy (n := 0) (by exact h.zero) (by omega))
      (exec_copy (n := 1) (by exact h.one) (by omega))
  apply Tally.cpu place.left run.within
  let b := u+4+l*unit src
  let g (i) := f i - score.bill δ b (c+l)
  have yieldPick (i) (hi : i ∈ choices V a v) (z : D) (same : Same s src z)
      (idx : z.regs 8 = .inl i.val) :
      Tally (Flat.step src program) score (pc+beginPick.size+reject.size,z) H B δ
        (b+2) (c+l) (f i) := by
    obtain ⟨t,pop,pick⟩ := remove_spec (h.keep same.high) (same.stored pool) i idx (by omega) fit
    apply Tally.cpu place.right.right pop.within
    have post := done i hi t ⟨pick.pool,pick.left,pick.size,pick.reader,
      fun j hj => (pick.mem j hj).trans (congrFun same.mem _)⟩
    rw [show pc+pivot.size = pc+beginPick.size+reject.size+remove.size by
      simp [pivot,Flat.Block.size,add_assoc]] at post
    exact post.mono (by unfold b; omega) le_rfl
  have pre (i) (hi : i ∈ choices V a v) :
      0 ≤ g i ∧ (score.deadline = true → B < b → 1 ≤ g i) := by
    let t := y.set 8 (.inl i.val)
    have keep : Same s src t := by
      refine ⟨rfl,?_,rfl,rfl,rfl⟩
      intro j hj
      obtain ⟨m₁,m₂,m₃,m₄⟩ := (show ∀ j : Reg, HighReg j → j ≠ 5 ∧ j ≠ 10 ∧ j ≠ 11 ∧ j ≠ 8
        by decide) j hj
      simp [t,y,Data.set,m₁,m₂,m₃,m₄]
    have z : Budget (Flat.step src program) score (pc+beginPick.size+reject.size,t) H B b (g i) :=
      (yieldPick i hi t keep rfl).mono (by omega) le_rfl
    exact ⟨z.nonneg,z.late⟩
  have fr := Frame.scratch run.within {5,10,11} (by decide)
  have start : Same s src y :=
    ⟨rfl,fun i hi => fr.reg i ((show ∀ j : Reg, HighReg j → j ∉ ({5,10,11} : Set Reg) by decide)
      i hi),rfl,rfl,rfl⟩
  have yes := wordLt_eval (s := y) (idx := 10) (len := 11)
    (Nat.two_pow_pos src.width) (by omega : 1 < 2^src.width) rfl rfl
  have hit (i) (hi : i ∈ choices V a v) (t : D) (same : Same s src t)
      (idx : t.regs 8 = .inl i.val) (no : (belowLength 10 11).eval src.width t = some false) :
      Budget (Flat.step src program) score (pc+beginPick.size,t) H B b (g i) :=
    Tally.chain (place.right.left.exit no) (yieldPick i hi t same idx)
  have all := reject_spec (u := u+4) (l := l) h pool rows ledger off fit hq le hist wide loss
    place.right.left g (fun i hi => (pre i hi).1) (fun i hi => (pre i hi).2) hit start yes
  refine all.mono le_rfl ?_
  have pos : (0:ℝ) < (choices V a v).card := by
    have := many pool a
    exact_mod_cast (show 0 < (choices V a v).card by omega)
  have sub : Budget.conditional (choices V a v) g =
      Budget.conditional (choices V a v) f - score.bill δ b (c+l) := by
    rw [Budget.conditional,Budget.conditional]
    simp only [g,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,sub_div,
      mul_div_cancel_left₀ _ pos.ne']
  rw [sub]
  have nn := add_nonneg (score.pay_nn (unit src) 2)
    (mul_nonneg (le_trans (by positivity) loss) score.risk_nn)
  have more := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ l by exact_mod_cast allow) nn
  unfold Score.bill Score.pay b retryLoss
  unfold Score.pay at more
  push_cast at more ⊢
  linarith

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot
