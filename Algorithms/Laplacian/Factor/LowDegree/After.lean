import Algorithms.Laplacian.Factor.LowDegree.Update

/-! Recover the live counters from the two sampled index arrays while
preserving the data needed to commit the fill edges. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section
variable {n M q w : ℕ} {x : Arena (n+1) M} {s y : D}
    {V dead : Finset (Fin (n+1))} {a : Store (n+1)} {L : Bag (n+1)}
    {k : Fin (n+1)} {z : Tape (degree a.edges k)}

theorem Counters.keep {t : D} (g : Counters x V a L s)
    (mem : ∀ i, base x ≤ i → i ≤ base x+(n+1) → t.mem i = s.mem i) :
    Counters x V a L t := by
  refine ⟨g.closed,(mem _ (by omega) le_rfl).trans g.value,?_⟩
  intro i hi
  obtain ⟨b,cell,eq⟩ := g.row i hi
  exact ⟨b,(mem _ (by omega) (by omega)).trans cell,eq⟩

private theorem preserveResult {b : Star (n+1)} {d t : D} (out : Clique.Result b x.scratch d s)
    (keep : ∀ j, Safe j → t.regs j = s.regs j)
    (rest : ∀ i, x.scratch ≤ i → t.mem i = s.mem i) : ∃ u, Clique.Result b x.scratch u t := by
  refine ⟨⟨d.regs,t.mem⟩,fun i hi => (keep i ((show ∀ j : Reg, Quantile.Machine.Preserved j → Safe j
      by decide) i hi)).trans (out.keep i hi),
    (keep 5 (by decide)).trans out.ret,(keep 6 (by decide)).trans out.left,
    (keep 4 (by decide)).trans out.right,(keep 7 (by decide)).trans out.values,
    (rest _ (by omega)).trans out.h₁,(rest _ (by unfold Clique.first; omega)).trans out.h₂,
    (rest _ (by unfold Clique.second Clique.first; omega)).trans out.h₃,
    ⟨fun i => (rest _ (by unfold Clique.first; omega)).trans (out.data.row i),
      fun i => (rest _ (by unfold Clique.second Clique.first; omega)).trans (out.data.col i),
      fun i => (rest _ (by unfold Clique.third Clique.second Clique.first; omega)).trans
        (out.data.weight i)⟩,fun _ _ => rfl⟩

private theorem endFit (p d w : ℕ) (h : p+4*d+3 < 2^w) :
    Clique.first p d + d < 2^w ∧ Clique.second p d + d < 2^w := by
  unfold Clique.second Clique.first; omega
theorem after (sampled : Sampled x y q dead a.edges k z s)
    (off : base x+(n+1)+2 = x.pool) (fit : x.high < 2^w)
    (ledger : Counters x V a L s) (size : a.edges.length ≤ M) (cap : L.length+M ≤ (n+1)*M)
    (ends : Indices y x.ends (endpoint a.edges k)) :
    ∃ t, ExecWithin w adjust s t (12+18*degree a.edges k) ∧
      Counters x (V.erase k) (a.step k z) (L ++ batch a.edges k z) t ∧
      Outside s t (base x) (n+1+1) ∧ Header x t ∧ t.regs 18 = .inl q ∧
      t.regs 2 = .inl (degree a.edges k) ∧
      ∃ u, Clique.Result (Quantile.sampled a.edges k z) x.scratch u t := by
  have eq := x.layout
  obtain ⟨d,out⟩ := sampled.result
  let b := Quantile.sampled a.edges k z
  have low : x.pool ≤ Clique.first x.scratch b.input.n :=
    le_trans (by omega : x.pool ≤ x.scratch) ((Nat.le_add_right _ _).trans (Nat.le_succ _))
  have low' : x.pool ≤ Clique.second x.scratch b.input.n :=
    low.trans ((Nat.le_add_right _ _).trans (Nat.le_succ _))
  have small := fits k size
  have pair : b.input.pairs = z := Quantile.pairs _ _ _
  have row : Indices s (Clique.first x.scratch b.input.n)
      (fun i => (draw a.edges k (z i)).a) := by
    intro i
    have cell : s.mem (Clique.first x.scratch b.input.n + i.val) = .inl (b.edge i).a.val :=
      out.data.row i
    rw [Star.edge,pair] at cell
    exact cell
  have col : Indices s (Clique.second x.scratch b.input.n)
      (fun i => (draw a.edges k (z i)).b) := by
    intro i
    have cell : s.mem (Clique.second x.scratch b.input.n + i.val) = .inl (b.edge i).b.val :=
      out.data.col i
    rw [Star.edge,pair] at cell
    exact cell
  have smallEnd : x.scratch + 4*degree a.edges k + 3 < 2^w := by omega
  obtain ⟨t,run,c,keep,mem⟩ := update_spec sampled.header off fit ledger size cap z sampled.len
    sampled.labels (fun i => (sampled.mem _ (by omega) (by omega)).trans (ends i))
    out.left out.right low low' (by exact (endFit _ _ _ smallEnd).1) (by exact (endFit _ _ _ smallEnd).2) row col
  have rest (i) (hi : x.scratch ≤ i) : t.mem i = s.mem i := mem i (by omega)
  refine ⟨_,run,c,mem,sampled.header.keep (fun j hj => keep j
    ((show ∀ j : Reg, HighReg j → Safe j by decide) j hj)),
    (keep 18 (by decide)).trans sampled.rem,(keep 2 (by decide)).trans sampled.len,
    preserveResult out keep rest⟩

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot
