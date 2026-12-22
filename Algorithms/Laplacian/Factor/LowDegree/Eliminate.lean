import Algorithms.Laplacian.Factor.LowDegree.Round
import Algorithms.Laplacian.Elimination.Theory.Incidence.LowDegree

/-! Run all pivots against the joint elimination and scan-count law.
The potential pays for inspecting stale incidences. It uses the same
edge history as the deterministic incidence-list implementation. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section
variable {M l n q pc H B u c : ℕ} {x : Arena (n+1) M} {s : D} {src : Source}
    {a : Store (n+1)} {L : Bag (n+1)} {dead V : Finset (Fin (n+1))}
    {δ : ℝ} {program : Flat.Program 24} {score : Score (Flat.Exit 24)}
    {v : Fin q → Fin (n+1)}

def credit (s : Source) {N : ℕ} (a : Store N) := (225+2*Tally.unitTime s)*a.draws
def loopTime (s : Source) {N : ℕ} (l q : ℕ) (z : Store N) (entries : ℕ) :=
  q*(l*unit s+110)+2+credit s z+7*entries

theorem pay_step {k : Fin (n+1)} (hk : k ∈ V) (t : Tape (degree a.edges k))
    {b e : ℕ} {z : Store (n+1)}
    (rest : b+credit src (a.step k t) ≤
      19*potential (L ++ batch a.edges k t) (V.erase k) + loopTime src l q z e) :
    price src l (degree L k) (degree a.edges k) (shortCost (weights a.edges k) t) + b + 2 +
      credit src a ≤ 19*potential L V +
        loopTime src l (q+1) z (shortCost (weights a.edges k) t + e) := by
  have p := pay L k hk (batch a.edges k t)
  rw [show (batch a.edges k t).length = degree a.edges k from List.length_ofFn] at p
  simp only [price,loopTime,credit,Store.step,Nat.succ_mul,Nat.mul_add,Nat.add_mul] at rest ⊢
  omega

def loop : Flat.Block 24 := .loop (belowLength 0 2) round

structure End (x : Arena (n+1) M) (s : D) (z : Store (n+1)) (t : D) : Prop where
  header : Header x t
  packed : Packed ∅ z x.factor ((n+1)*M) t
  cap : z.draws ≤ (n+1)*M
  mem : ∀ j, j < base x → t.mem j = s.mem j

open Finset

theorem unroll {v : Fin (q+1) → Fin (n+1)} (pool : Pool.Machine.Stored V v x.pool s)
    (a : Store (n+1)) (f : Low.Outcome (n+1) → ℝ) (c : ℝ) :
    Low.joint V a f + c =
      Budget.conditional (choices V a v) (fun i => ∑ t, prob (weights a.edges (v i)) t *
        (Low.joint (V.erase (v i)) (a.step (v i) t) (f ∘ Low.charge a (v i) t) + c)) := by
  have pos : 0 < ((choices V a v).card:ℝ) := by
    have := many pool a
    exact_mod_cast (show 0 < (choices V a v).card by omega)
  have ne : V.Nonempty := card_pos.mp (by rw [pool_size pool]; omega)
  rw [Low.joint_step ne,← image pool a,sum_image pool.inj.injOn,
    card_image_of_injective _ pool.inj,Budget.conditional]
  simp only [mul_add,sum_add_distrib,← sum_mul,prob_sum _ (weights_pos _ _),one_mul,sum_const,
    nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ pos.ne']

theorem loop_spec (h : State src x V v a dead L s) (space : Space src (n+1) M δ)
    (hq : q ≤ n) (le : a.edges.length ≤ M) (fit : x.high < 2^src.width)
    (ledger : Counters x V a L s) (off : base x+(n+1)+2 = x.pool) (allow : 2 ≤ l)
    (place : Flat.Placed src program pc loop)
    (f : Low.Outcome (n+1) → ℝ)
    (done : ∀ z t b, End x s z.1 t → Low.Path V a z.1 → a.draws ≤ z.1.draws →
      b+credit src a ≤ 19*potential L V + loopTime src l q z.1 z.2 →
      Tally (Flat.step src program) score (pc+loop.size,t) H B δ
        (u+b) (c+q*l+2*(z.1.draws-a.draws)) (f z)) :
    Tally (Flat.step src program) score (pc,s) H B δ u c
      (Low.joint V a f + q*(retryLoss l*score.risk)) := by
  induction q generalizing V a dead L s u c f with
  | zero =>
    have empty : V = ∅ := by ext k; simp [h.pool.mem]
    subst V
    have test := wordLt_eval (Nat.two_pow_pos src.width) (Nat.two_pow_pos src.width)
      h.header.zero h.pool.size
    apply Tally.chain (place.exit (test.trans (by simp)))
    have post := done (a,0) s 2 ⟨h.header,h.packed,by simpa using h.draws,fun _ _ => rfl⟩
      (.stop _) le_rfl (by simp [loopTime])
    simpa [Low.joint_empty] using! post
  | succ q ih =>
    have eq := x.layout
    have test := wordLt_eval (Nat.two_pow_pos src.width) (by omega : q+1 < 2^src.width)
      h.header.zero h.pool.size
    apply Tally.next (place.enter (test.trans (by simp)))
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,unroll h.pool]
    apply round_spec h space hq le fit ledger off allow place.body
    intro i accept t y next counts mem
    apply Tally.next place.back
    apply ih next (by omega) (step_size le (v i) t) counts
    intro z r b out path ge cost
    have hk := (h.pool.mem (v i)).mpr ⟨i,rfl⟩
    have fee := pay_step hk t cost
    change a.draws+degree a.edges (v i) ≤ z.1.draws at ge
    have post := done (Low.charge a (v i) t z) r _
      ⟨out.header,out.packed,out.cap,fun j hj => (out.mem j hj).trans (mem j hj)⟩
      (.step ((choices_mem _).mp accept) t path) (by exact (Nat.le_add_right _ _).trans ge) fee
    simp only [Low.charge,Function.comp_apply,Store.step] at post ⊢
    rw [show c+l+2*degree a.edges (v i)+q*l+2*(z.1.draws-(a.draws+degree a.edges (v i))) =
      c+(q+1)*l+2*(z.1.draws-a.draws) by rw [Nat.succ_mul q]; omega]
    exact post.mono (by omega) le_rfl

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot
