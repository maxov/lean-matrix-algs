import Algorithms.Laplacian.Factor.LowDegree.Test
import Algorithms.Machine.Randomness.Online.Rejection

/-! Run the uniform sampler inside the rejection loop. A rejected
proposal preserves the entire memory and the pool header. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section
variable {n M q H B pc u c l : ℕ} {x : Arena (n+1) M} {s : D}
    {V : Finset (Fin (n+1))} {a : Store (n+1)} {L : Bag (n+1)}
    {v : Fin (q+1) → Fin (n+1)} {src : Source} {δ : ℝ}
    {program : Flat.Program 24} {score : Score (Flat.Exit 24)}

def proposal : Flat.Block 24 := .seq Uniform.sample (.cpu inspect)
def reject : Flat.Block 24 := .loop (belowLength 10 11) proposal
def unit (src : Source) := Tally.unitTime src+18

structure Same (s : D) (src : Source) (t : D) : Prop where
  mem : t.mem = s.mem
  high : ∀ j, HighReg j → t.regs j = s.regs j
  size : t.regs 2 = s.regs 2
  pool : t.regs 4 = s.regs 4
  radix : t.regs 5 = .inl (2^src.bits)

theorem Same.stored {t : D} (g : Same s src t) (p : Pool.Machine.Stored V v x.pool s) :
    Pool.Machine.Stored V v x.pool t :=
  ⟨(g.high 1 (by decide)).trans p.one,g.size.trans p.size,g.pool.trans p.base,
    fun j => (congrFun g.mem _).trans (p.labels j),p.inj,p.mem⟩

theorem reject_spec (h : Header x s) (pool : Pool.Machine.Stored V v x.pool s)
    (rows : Rows ((n+1)*M) x.rows L s) (ledger : Counters x V a L s)
    (off : base x+(n+1)+2 = x.pool) (fit : x.high < 2^src.width)
    (hq : q+1 ≤ n) (le : a.edges.length ≤ M) (hist : L.length ≤ (n+1)*M)
    (wide : 2*(q+1) ≤ 2^src.bits) (loss : (↑(q+1:ℕ):ℝ)/(↑(2^src.bits:ℕ):ℝ) ≤ δ)
    (place : Flat.Placed src program pc reject)
    (f : Fin (q+1) → ℝ)
    (nn : ∀ i ∈ choices V a v, 0 ≤ f i)
    (late : ∀ i ∈ choices V a v, score.deadline = true → B < u+l*unit src → 1 ≤ f i)
    (done : ∀ i ∈ choices V a v, ∀ t, Same s src t → t.regs 8 = .inl i.val →
      (belowLength 10 11).eval src.width t = some false →
      Budget (Flat.step src program) score (pc,t) H B (u+l*unit src) (f i))
    {y : D} (start : Same s src y) (yes : (belowLength 10 11).eval src.width y = some true) :
    Budget (Flat.step src program) score (pc,y) H B u
      (Budget.conditional (choices V a v) f +
       2*(score.pay (unit src) 2 + δ*score.risk) + (1/2:ℝ)^l*score.risk) := by
  let S := choices V a v
  let P (z : Flat.State 24) := z.1 = pc ∧ Same s src z.2 ∧
    (belowLength 10 11).eval src.width z.2 = some true
  have pos : 0 < S.card := by have : q+1 ≤ 2*S.card := many pool a; omega
  have fee : 0 ≤ score.pay (unit src) 2 + δ*score.risk :=
    add_nonneg (score.pay_nn ..) (mul_nonneg (le_trans (by positivity) loss) score.risk_nn)
  apply Budget.retry (U := unit src) (Nat.succ_pos _) (many pool a) P ⟨rfl,start,yes⟩ f nn fee l _
    (by unfold unit; omega)
  · rintro j hj b room ⟨i,z⟩ ⟨rfl',g,test⟩ r again
    change i = pc at rfl'
    subst i
    change Same s src z at g
    have hd := h.keep g.high
    have pz := g.stored pool
    let F (i : Fin (q+1)) := if i ∈ S then f i else r
    let price (i) := score.pay 16 0 + (score.pay 1 0 + F i)
    have draw : Uniform.Input src (q+1) z := ⟨Nat.succ_pos _,wide,hd.one,pz.size,g.radix⟩
    have next (i : Fin (q+1)) :
        Budget (Flat.step src program) score
          (pc+2+Uniform.sample.size,Uniform.state z (q+1) (2^src.bits) i.val)
          j B (b+1+(src.cost+10)) (price i) := by
      let d := Uniform.state z (q+1) (2^src.bits) i.val
      have dd : Header x d := ⟨⟨hd.one,hd.lengths,hd.labels,hd.weights,hd.dim⟩,hd.zero,hd.size⟩
      have pd : Pool.Machine.Stored V v x.pool d :=
        ⟨pz.one,pz.size,pz.base,pz.labels,pz.inj,pz.mem⟩
      have rd := rows.keep (t := d) hist (fun _ _ _ => congrFun g.mem _)
      have ld : Counters x V a L d := by
        refine ⟨ledger.closed,(congrFun g.mem _).trans ledger.value,?_⟩
        intro k hk
        obtain ⟨a,cell,de⟩ := ledger.row k hk
        exact ⟨a,(congrFun g.mem _).trans cell,de⟩
      obtain ⟨t,run,cmp⟩ := inspect_spec dd pd rd ld off fit hq le hist i rfl
      have fr := Frame.scratch run.within {9,10,11,14} (by decide)
      have keep : Same s src t := by
        refine ⟨fr.mem_eq.trans g.mem,?_,(fr.reg 2 (by decide)).trans g.size,
          (fr.reg 4 (by decide)).trans g.pool,(fr.reg 5 (by decide)).trans g.radix⟩
        intro k hk
        have ok := (show ∀ j : Reg, HighReg j → j ∉ ({9,10,11,14} : Set Reg) ∧
          j ≠ 8 ∧ j ≠ 9 by decide) k hk
        rw [fr.reg k ok.1]
        simpa only [d,Uniform.state,Data.set,Function.update_of_ne ok.2.1,
          Function.update_of_ne ok.2.2] using g.high k hk
      apply Budget.cpu place.body.right run.within
      rw [show pc+2+Uniform.sample.size+inspect.size = pc+2+proposal.size by
        simp [proposal,Flat.Block.size,add_assoc]]
      apply Budget.next place.back
      have time : b+1+(src.cost+10)+16+1 ≤ b+unit src := by unfold unit Tally.unitTime; omega
      by_cases accept : i ∈ choices V a v
      · rw [show F i = f i from ite_eq_left accept]
        exact (done i accept t keep (fr.reg 8 (by decide)) (cmp.trans (by simp [accept]))).reserve
          (by omega) fun d => time.trans (room d)
      rw [show F i = r from ite_eq_right accept]
      exact (again (pc,t) ⟨rfl,keep,cmp.trans (by simp [accept])⟩).mono time le_rfl
    have paid := Budget.tick (place.enter test) (Budget.uniform draw place.body.left price next)
    refine paid.mono le_rfl ?_
    have risk := mul_le_mul_of_nonneg_right loss score.risk_nn
    have eq : Random.mean price = score.pay 16 0 + (score.pay 1 0 + Random.mean F) := by
      unfold price
      rw [Random.mean_add,Random.mean_add,Random.mean_const,Random.mean_const]
    rw [eq]
    change _ ≤ Random.mean F + _
    unfold Uniform.loss unit Tally.unitTime Score.pay
    push_cast at risk ⊢
    linarith
  intro hard exp
  rw [Budget.conditional,le_div_iff₀ (by exact_mod_cast pos : 0 < (S.card:ℝ)),one_mul]
  exact le_trans (by simp : ((choices V a v).card:ℝ) ≤ ∑ _ ∈ choices V a v, (1:ℝ))
    (Finset.sum_le_sum fun i hi => late i hi hard exp)

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot
