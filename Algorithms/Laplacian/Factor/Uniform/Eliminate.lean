import Algorithms.Laplacian.Factor.Uniform.Round

/-! Run all pivots against the joint elimination and scan-count law.
The potential pays for inspecting stale incidences. It uses the same
edge history as the deterministic incidence-list implementation. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section
variable {M n q pc H B u c : ℕ} {x : Arena (n+1) M} {s : D} {src : Source}
    {a : Store (n+1)} {L : Bag (n+1)} {dead V : Finset (Fin (n+1))}
    {δ : ℝ} {program : Flat.Program 24} {score : Score (Flat.Exit 24)}
    {v : Fin q → Fin (n+1)}

def credit (s : Source) {N : ℕ} (a : Store N) := (207+2*Tally.unitTime s)*a.draws
def loopTime (s : Source) {N : ℕ} (q : ℕ) (z : Store N) (entries : ℕ) :=
  q*(Tally.unitTime s+94)+2+credit s z+7*entries

theorem pay_step {k : Fin (n+1)} (hk : k ∈ V) (t : Tape (degree a.edges k))
    {b e : ℕ} {z : Store (n+1)}
    (rest : b+credit src (a.step k t) ≤
      19*potential (L ++ batch a.edges k t) (V.erase k) + loopTime src q z e) :
    price src (degree L k) (degree a.edges k) (Quantile.scanCost (weights a.edges k) t) + b + 2 +
      credit src a ≤ 19*potential L V +
        loopTime src (q+1) z (Quantile.scanCost (weights a.edges k) t + e) := by
  have p := pay L k hk (batch a.edges k t)
  rw [show (batch a.edges k t).length = degree a.edges k from List.length_ofFn] at p
  simp only [price,loopTime,credit,Store.step,Nat.succ_mul,Nat.mul_add,Nat.add_mul] at rest ⊢
  omega

def loop : Flat.Block 24 := .loop (belowLength 0 2) round

structure End (x : Arena (n+1) M) (s : D) (z : Store (n+1)) (t : D) : Prop where
  header : Header x t
  packed : Packed ∅ z x.factor ((n+1)*M) t
  cap : z.draws ≤ (n+1)*M
  mem : ∀ j, j < x.pool → t.mem j = s.mem j

theorem loop_spec (bins : Bins) (h : State src x V v a dead L s) (space : Space src (n+1) M δ)
    (hq : q ≤ n) (le : a.edges.length ≤ M) (fit : x.high < 2^src.width)
    (place : Flat.Placed src program pc loop)
    (f : Discrete.Result (n+1) → ℝ)
    (done : ∀ z t b, End x s z.1 t → Path V a z.1 → a.draws ≤ z.1.draws →
      b+credit src a ≤ 19*potential L V + loopTime src q z.1 z.2 →
      Tally (Flat.step src program) score (pc+loop.size,t) H B δ
        (u+b) (c+q+2*(z.1.draws-a.draws)) (f z)) :
    Tally (Flat.step src program) score (pc,s) H B δ u c
      (Discrete.ideal bins v (by omega) a le f) := by
  induction q generalizing V a dead L s u c f with
  | zero =>
    have empty : V = ∅ := by ext k; simp [h.pool.mem]
    subst V
    have test := wordLt_eval (Nat.two_pow_pos src.width) (Nat.two_pow_pos src.width)
      h.header.zero h.pool.size
    apply Tally.chain (place.exit (test.trans (by simp)))
    have post := done (a,0) s 2 ⟨h.header,h.packed,by simpa using h.draws,fun _ _ => rfl⟩
      (.stop _) le_rfl (by simp [loopTime])
    simpa [Discrete.ideal,average,follow,scans] using! post
  | succ q ih =>
    have eq := x.layout
    have test := wordLt_eval (Nat.two_pow_pos src.width) (by omega : q+1 < 2^src.width)
      h.header.zero h.pool.size
    apply Tally.next (place.enter (test.trans (by simp)))
    rw [Discrete.ideal_step bins h.pool.inj]
    let g (i : Fin (q+1)) (t : Tape (degree a.edges (v i))) :=
      Discrete.ideal bins (v ∘ Pool.remove i) (by omega) (a.step (v i) t)
        (step_size le (v i) t) (f ∘ Discrete.charge a (v i) t)
    have decomp : (∑ i, ∑ t, prob (weights a.edges (v i)) t * g i t) / (q+1:ℕ) =
        Random.mean (fun i => ∑ t, prob (weights a.edges (v i)) t * g i t) := by
      rw [Random.mean,Fintype.card_fin]
    rw [show _ = Random.mean (fun i => ∑ t, prob (weights a.edges (v i)) t * g i t) from decomp]
    apply round_spec h space hq le fit place.body g
    intro i t y next mem
    apply Tally.next place.back
    apply ih next (by omega) (step_size le (v i) t)
    intro z r b out path ge cost
    have hk := (h.pool.mem (v i)).mpr ⟨i,rfl⟩
    have fee := pay_step hk t cost
    change a.draws+degree a.edges (v i) ≤ z.1.draws at ge
    have post := done (Discrete.charge a (v i) t z) r _
      ⟨out.header,out.packed,out.cap,fun j hj => (out.mem j hj).trans (mem j hj)⟩
      (.step hk t path) (by exact (Nat.le_add_right _ _).trans ge) fee
    simp only [Discrete.charge,Function.comp_apply,Store.step] at post ⊢
    rw [show c+1+2*degree a.edges (v i)+q+2*(z.1.draws-(a.draws+degree a.edges (v i))) =
      c+(q+1)+2*(z.1.draws-a.draws) by omega]
    exact post.mono (by omega) le_rfl

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact
