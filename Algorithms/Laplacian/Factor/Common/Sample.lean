import Algorithms.Laplacian.Factor.Common.Feed

namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online Quantile.Machine.Bucket.Online
noncomputable section

variable {M n q pc H B u c : ℕ} {x : Arena (n+1) M} {s : D} {src : Source}
    {L : Bag (n+1)} {k : Fin (n+1)} {dead : Finset (Fin (n+1))}
    {δ : ℝ} {program : Flat.Program 24} {score : Score (Flat.Exit 24)}

def sample : Flat.Block 24 := .seq (.cpu (.seq mark feed)) clique

structure Sampled (x : Arena (n+1) M) (s : D) (q : ℕ) (dead : Finset (Fin (n+1)))
    (L : Bag (n+1)) (k : Fin (n+1)) (t : Tape (degree L k)) (z : D) : Prop where
  header : Header x z
  rem : z.regs 18 = .inl q
  len : z.regs 2 = .inl (degree L k)
  flags : Marked (insert k dead) x.flags z
  labels : z.regs 16 = .inl x.ends
  result : ∃ y, Clique.Result (Quantile.sampled L k t) x.scratch y z
  mem : ∀ i, i < x.scratch → i ≠ x.flags+k.val → z.mem i = s.mem i

theorem sample_spec (h : Ready x k s) (size : s.regs 19 = .inl M) (rem : s.regs 14 = .inl q)
    (len : s.regs 2 = .inl (degree L k)) (ends : Indices s x.ends (endpoint L k))
    (wt : Holds s x.wt (weights L k)) (radix : ReadyRadix src x s)
    (flags : Marked dead x.flags s) (hq : q ≤ n+1) (le : L.length ≤ M)
    (fit : x.high < 2^src.width) (range : Range src (degree L k) δ)
    (place : Flat.Placed src program pc sample) (f : Tape (degree L k) → ℝ)
    (done : ∀ t z, Sampled x s q dead L k t z →
      Tally (Flat.step src program) score (pc+sample.size,z) H B δ
        (u+14+Quantile.Machine.Bucket.Online.cost src (weights L k) t) (c+2*degree L k) (f t)) :
    Tally (Flat.step src program) score (pc,s) H B δ u c
      (∑ t, prob (weights L k) t * f t) := by
  have eq := x.layout
  have deg : degree L k ≤ M := fits k le
  obtain ⟨a,m,fl,fr⟩ := mark_spec h flags fit
  have reader := h.keep (t := a) (by
    intro i hi
    apply fr.reg
    exact (show ∀ j : Reg, Machine.Fixed j → j ∉ ({10} : Set Reg) by decide) _ hi)
  have ra : ReadyRadix src x a := (fr.mem _ (by simp; omega)).trans radix
  obtain ⟨y,r,r₁,r₂,dst,qleft,hd,yl,yw,ye,my⟩ := feed_spec reader
    ((fr.reg 19 (by decide)).trans size) ((fr.reg 14 (by decide)).trans rem)
    ((fr.reg 2 (by decide)).trans len) ra hq fit
  have mem (i) (hi : i ≠ x.flags+k.val) : y.mem i = s.mem i :=
    (congrFun my i).trans (fr.mem i hi)
  have start : Start src x.scratch (weights L k) y :=
    ⟨⟨hd.one,yl⟩,hd.zero,dst,⟨x.wt,yw,by omega,fun i => (mem _ (by omega)).trans (wt i)⟩,
      weights_pos L k,r₁,r₂,by omega⟩
  apply Tally.cpu place.left (m.seq r).within
  apply clique_spec start ⟨x.ends,ye,by omega,fun i => (mem _ (by omega)).trans (ends i)⟩
    range (by omega) place.right f
  intro t z out
  have post := done t z ⟨hd.keep (fun j hj => out.keep j
      (by unfold Quantile.Machine.Preserved; unfold HighReg at hj; omega)),
    (out.keep 18 (by decide)).trans qleft,(out.keep 2 (by decide)).trans yl,
    fun j => (out.rest _ (by omega)).trans ((congrFun my _).trans (fl j)),(out.keep 16 (by decide)).trans ye,⟨y,out⟩,
    fun i hi ne => (out.rest i (.inl hi)).trans (mem i ne)⟩
  rw [show pc+sample.size = pc+(Flat.Block.cpu (.seq mark feed)).size+clique.size by
    simp [sample,Flat.Block.size,add_assoc]] at post
  exact post

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact
