import Algorithms.Laplacian.Factor.Storage.Step.Transition
import Algorithms.Laplacian.Factor.LowDegree.After
import Algorithms.Laplacian.Factor.LowDegree.Pivot
import Algorithms.Laplacian.Factor.Common.State

/-! Only accepted proposals reach the costly row projection. Update the
counters before the fill arrays are reused. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section
variable {M n q l pc H B u c : ℕ} {x : Arena (n+1) M} {s : D} {src : Source}
    {a : Store (n+1)} {L : Bag (n+1)} {dead V : Finset (Fin (n+1))}
    {δ : ℝ} {program : Flat.Program 24} {score : Score (Flat.Exit 24)}

def round : Flat.Block 24 := .seq pivot (.seq (.cpu projectRow) (.seq sample (.seq (.cpu adjust) (.cpu commit))))

def price (s : Source) (l h d e : ℕ) :=
  l*unit s+108+19*h+(187+2*Tally.unitTime s)*d+7*e

theorem round_spec {v : Fin (q+1) → Fin (n+1)}
    (h : State src x V v a dead L s) (space : Space src (n+1) M δ)
    (hq : q+1 ≤ n) (le : a.edges.length ≤ M) (fit : x.high < 2^src.width)
    (ledger : Counters x V a L s) (off : base x+(n+1)+2 = x.pool) (allow : 2 ≤ l)
    (place : Flat.Placed src program pc round)
    (f : (i : Fin (q+1)) → Tape (degree a.edges (v i)) → ℝ)
    (done : ∀ i ∈ choices V a v, ∀ z t, State src x (V.erase (v i)) (v ∘ Pool.remove i) (a.step (v i) z)
      (insert (v i) dead) (L ++ batch a.edges (v i) z) t →
      Counters x (V.erase (v i)) (a.step (v i) z) (L ++ batch a.edges (v i) z) t →
      (∀ j, j < base x → t.mem j = s.mem j) →
      Tally (Flat.step src program) score (pc+round.size,t) H B δ
        (u+price src l (degree L (v i)) (degree a.edges (v i))
          (shortCost (weights a.edges (v i)) z)) (c+l+2*degree a.edges (v i)) (f i z)) :
    Tally (Flat.step src program) score (pc,s) H B δ u c
      (Budget.conditional (choices V a v) (fun i => ∑ z, prob (weights a.edges (v i)) z * f i z) +
        retryLoss l * score.risk) := by
  have eq := x.layout
  have cap := h.history
  rw [Nat.succ_mul] at cap
  apply pivot_spec h.header h.pool h.rows ledger h.tape off fit hq le (by omega)
    (by have := space.size; omega) (space.uniform _ (by omega)) allow place.left
  intro i accept y pick
  let k := v i
  have bound := fits k le
  obtain ⟨z,run,rz,sz,lz,len,labels,wt,packed,ry,fz,mz⟩ :=
    h.project i pick.reader pick.size pick.mem le fit
  have radix : ReadyRadix src x z :=
    (mz _ (by omega)).trans ((pick.mem _ (by omega)).trans h.tape)
  apply Tally.cpu place.right.left run
  apply sample_spec rz sz (lz.trans pick.left) len labels wt radix fz (by omega) le fit
    (space.rows _ bound) place.right.right.left (f i)
  intro t g sampled
  have cg := ledger.keep (t := g) (fun j _ hi =>
    (sampled.mem j (by omega) (by omega)).trans ((mz j (by omega)).trans (pick.mem j (by omega))))
  obtain ⟨g',changeRun,c',old,h',rem',len',d,out⟩ := after sampled off fit cg le (by omega) labels
  have mem (j) (lo : x.pool-1 ≤ j) (hi : j < x.scratch) (avoid : j ≠ x.flags+k.val) :
      g'.mem j = z.mem j := (old _ (by omega)).trans (sampled.mem j hi avoid)
  apply Tally.cpu place.right.right.right.left changeRun
  have same : (Quantile.sampled a.edges k t).input.n = degree a.edges k := rfl
  obtain ⟨r,scatter,mt,advance⟩ := h.advance i t bound (by omega) fit pick.pool mz ry
    (packed t) h' rem' len' out same (Quantile.edges _ _ _)
    (fun j => (old _ (by omega)).trans (sampled.flags j)) (fun j lo => mem j (by omega))
  have low (j) (lo : x.pool-1 ≤ j) (hj : j < x.flags) : r.mem j = y.mem j :=
    (mt j (by omega)).trans ((mem j lo (by omega) (by omega)).trans (mz j (by omega)))
  have pre (j) (hj : j < base x) : r.mem j = s.mem j :=
    (mt j (by omega)).trans ((old j (.inl hj)).trans
      ((sampled.mem j (by omega) (by omega)).trans ((mz j (by omega)).trans (pick.mem j (by omega)))))
  have state : State src x (V.erase k) (v ∘ Pool.remove i) (a.step k t)
      (insert k dead) (L ++ batch a.edges k t) r := by
    exact advance ((low _ (by omega) (by omega)).trans ((pick.mem _ (by omega)).trans h.tape))
  apply Tally.cpu place.right.right.right.right scatter
  have post := done i accept t r state (c'.keep fun j _ hi => mt _ (by omega)) pre
  rw [show pc+round.size = pc+pivot.size+projectRow.size+sample.size+adjust.size+commit.size by
    simp [round,Flat.Block.size,add_assoc]] at post
  exact post.mono (by
    unfold price Quantile.Machine.Bucket.Online.cost
    rw [same]
    unfold k
    exact le_of_eq (by ring)) le_rfl

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot
