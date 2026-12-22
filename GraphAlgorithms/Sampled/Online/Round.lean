import GraphAlgorithms.Sampled.Online.Sample
import AlgorithmMath.Graph.Incidence.Discrete.Law

namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section
variable {M n q pc H B u c : ℕ} {x : Arena (n+1) M} {s : D} {src : Source}
    {a : Store (n+1)} {L : Bag (n+1)} {dead V : Finset (Fin (n+1))}
    {δ : ℝ} {program : Flat.Program 24} {score : Score (Flat.Exit 24)}

abbrev State (src : Source) (x : Arena (n+1) M) := StateWith (q := q) x (ReadyRadix src x)

structure Space (s : Source) (N M : ℕ) (δ : ℝ) : Prop where
  rows : ∀ d ≤ M, Quantile.Machine.Bucket.Online.Range s d δ
  size : 2*N ≤ 2^s.bits
  uniform : ∀ d ≤ N, (d:ℝ)/(↑(2^s.bits:ℕ):ℝ) ≤ δ

def round : Flat.Block 24 := .seq pivot (.seq (.cpu projectRow) (.seq sample (.cpu commit)))

def price (s : Source) (h d e : ℕ) :=
  Tally.unitTime s+92+19*h+(169+2*Tally.unitTime s)*d+7*e

theorem round_spec {v : Fin (q+1) → Fin (n+1)}
    (h : State src x V v a dead L s) (space : Space src (n+1) M δ)
    (hq : q+1 ≤ n) (le : a.edges.length ≤ M) (fit : x.high < 2^src.width)
    (place : Flat.Placed src program pc round)
    (f : (i : Fin (q+1)) → Tape (degree a.edges (v i)) → ℝ)
    (done : ∀ i z t, State src x (V.erase (v i)) (v ∘ Pool.remove i) (a.step (v i) z)
      (insert (v i) dead) (L ++ batch a.edges (v i) z) t →
      (∀ j, j < x.pool → t.mem j = s.mem j) →
      Tally (Flat.step src program) score (pc+round.size,t) H B δ
        (u+price src (degree L (v i)) (degree a.edges (v i))
          (Quantile.scanCost (weights a.edges (v i)) z)) (c+1+2*degree a.edges (v i)) (f i z)) :
    Tally (Flat.step src program) score (pc,s) H B δ u c
      (Random.mean (fun i => ∑ z, prob (weights a.edges (v i)) z * f i z)) := by
  have eq := x.layout
  apply pivot_spec h.header h.pool h.tape (by omega) fit
    (by have := space.size; omega) (space.uniform _ (by omega)) place.left
  intro i y pick
  let k := v i
  have hk := (h.pool.mem k).mpr ⟨i,rfl⟩
  have away : k ≠ 0 := fun e => h.ground (e ▸ hk)
  have bound := fits k le
  have hc := h.history
  have dc := h.draws
  rw [Nat.succ_mul] at hc dc
  have ry := h.rows.keep (t := y) (by omega) (fun j lo _ => pick.mem j (by omega))
  have fy : Marked dead x.flags y := fun j => (pick.mem _ (by omega)).trans (h.marked j)
  have py := h.packed.keep (t := y) (by omega) (fun j lo _ => pick.mem j (by omega))
  obtain ⟨z,run,rz,sz,lz,len,labels,wt,packed,mz⟩ := projectRow_spec pick.reader pick.size ry fy py
    h.edges hk (h.fresh k hk) away (by omega) (by omega) le fit (fun j => (j,j))
  have fz : Marked dead x.flags z := fun j => (mz _ (by omega)).trans (fy j)
  have radix : ReadyRadix src x z :=
    (mz _ (by omega)).trans ((pick.mem _ (by omega)).trans h.tape)
  apply Tally.cpu place.right.left run
  apply sample_spec rz sz (lz.trans pick.left) len labels wt radix fz (by omega) le fit
    (space.rows _ bound) place.right.right.left (f i)
  intro t g sampled
  obtain ⟨d,out⟩ := sampled.result
  have rg := ry.keep (t := g) (by omega) (fun j lo hi =>
    (sampled.mem j (by omega) (by omega)).trans (mz j hi))
  have same : (Quantile.sampled a.edges k t).input.n = degree a.edges k := rfl
  obtain ⟨r,scatter,ht,num,base,rows,mt⟩ := commit_spec sampled.header sampled.rem sampled.len out rg
    (by rw [same]; omega) (by omega) bound fit
  rw [Quantile.edges] at rows
  have low (j) (hj : j < x.flags) : r.mem j = y.mem j :=
    (mt j (by omega)).trans ((sampled.mem j (by omega) (by omega)).trans (mz j (by omega)))
  have pre (j) (hj : j < x.pool) : r.mem j = s.mem j :=
    (low j (by omega)).trans (pick.mem j (.inl hj))
  have state : State src x (V.erase k) (v ∘ Pool.remove i) (a.step k t)
      (insert k dead) (L ++ batch a.edges k t) r := by
    refine ⟨ht,⟨ht.one,num,base,fun j => (low _ (by omega)).trans (pick.pool.labels j),
      pick.pool.inj,pick.pool.mem⟩,rows,fun j => (mt _ (by omega)).trans (sampled.flags j),?_,
      (pre _ (by omega)).trans h.tape,?_,?_,?_,?_,?_⟩
    · apply Packed.keep (a := a.step k t) (s := z) ⟨packed.nn,packed.zero,packed.pivot,packed.ops⟩
        (by change a.draws + degree a.edges k ≤ _; omega)
      intro j lo hi
      exact (mt j (by omega)).trans (sampled.mem j (by omega) (by omega))
    · have insert (E : Bag (n+1)) (e : live dead L = E) (t : Tape (degree E k)) :
          live (insert k dead) (L ++ batch E k t) = Elim.update E k t := by
        subst E
        exact insert_batch dead L k t
      exact insert _ h.edges t
    · intro j hv
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hv
      exact fun hj => (Finset.mem_insert.mp hj).elim ne (h.fresh j mem)
    · exact fun hz => h.ground (Finset.mem_of_mem_erase hz)
    · rw [List.length_append,show (batch a.edges k t).length = degree a.edges k from List.length_ofFn]
      omega
    change a.draws + degree a.edges k + q*M ≤ _
    omega
  apply Tally.cpu place.right.right.right scatter
  have post := done i t r state pre
  rw [show pc+round.size = pc+pivot.size+projectRow.size+sample.size+commit.size by
    simp [round,Flat.Block.size,add_assoc]] at post
  exact post.mono (by
    unfold price Quantile.Machine.Bucket.Online.cost
    rw [same]
    unfold k
    have le : shortCost (weights a.edges (v i)) t ≤ Quantile.scanCost (weights a.edges (v i)) t :=
      capped_le ..
    simp only [Nat.add_mul]
    omega) le_rfl

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact
