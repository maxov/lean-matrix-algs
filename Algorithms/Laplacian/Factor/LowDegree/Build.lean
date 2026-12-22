import Algorithms.Laplacian.Factor.Common.Packing
import Algorithms.Laplacian.Factor.LowDegree.Eliminate
import Algorithms.Laplacian.Factor.LowDegree.Initialize
import Algorithms.Laplacian.Variants.Tickets.Radix.Build

/-! Compose initialization, exact randomized elimination and sparse
output packing. Both output and work are indexed by the ideal law. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online MatrixAlgorithms.SparseFactor
open Refinement (Problem cache)
open Radix (layout)
noncomputable section

variable {r l pc H B u c : ℕ} {s : D} {a : Problem} {src : Online.Source}
    {δ : ℝ} {program : Flat.Program 24} {score : Score (Flat.Exit 24)}

def builder : Flat.Block 24 :=
  .seq (.cpu Radix.initializeRows) (.seq (.cpu initCounts) (.seq loop (.cpu Radix.pack)))

def overhead (s : Online.Source) (n l : ℕ) := 11+8*(n+1) + n*(l*unit s+110)

def work (s : Online.Source) (n m r l : ℕ) (z : Low.Outcome (n+1)) :=
  fixed s n m r + overhead s n l + (246+2*Tally.unitTime s)*z.1.draws + 7*z.2

def law (a : Problem) (nn : ∀ i, 0 ≤ a.x i) (hr : 0 < r) :=
  Low.joint (active a.n) (Elim.setupNonneg a.G a.x nn r hr)

theorem builder_spec (nn : ∀ i, 0 ≤ a.x i) (hr : 0 < r)
    (hn : 1 < a.n) (closed : Low.Closed (active a.n) (Elim.setupNonneg a.G a.x nn r hr))
    (allow : 2 ≤ l)
    (zero : s.regs 0 = .inl 0) (data : OutputsSlice s.mem 0 (Refinement.enc.encode a))
    (count : s.mem (cache a) = .inl r) (radix : ReadyRadix src (layout a r) s)
    (hw : Cslib.WordRAM.logWidth 8 (volume a.n a.m r) ≤ src.width)
    (space : Space src (a.n+1) ((a.m+a.n)*r) δ)
    (place : Flat.Placed src program pc builder)
    (f : Low.Outcome (a.n+1) → ℝ)
    (done : ∀ z F t, Represents z.1 F → Low.Path (active a.n) (Elim.setupNonneg a.G a.x nn r hr) z.1 →
      slice 7 resultEnc src.width ⟨a.n,F⟩ t →
      Tally (Flat.step src program) score (pc+builder.size,t) H B δ
        (u+work src a.n a.m r l z) (c+a.n*l+2*z.1.draws) (f z)) :
    Tally (Flat.step src program) score (pc,s) H B δ u c (law a nn hr f + ↑a.n*(retryLoss l*score.risk)) := by
  let x := layout a r
  let A := Schur.grounded a.G a.x nn
  let L := Elim.split A r hr
  have cap : L.length ≤ (a.m+a.n)*r := split_size A r hr
  obtain ⟨wide,old,fit,_⟩ := Radix.space a r hw
  have eq := x.layout
  have same : (layout a r).pool = x.pool := rfl
  obtain ⟨y,init,h,_⟩ := Radix.initialize_with (a := a) (source := ReadyRadix src x)
    nn hr zero data count (fun t keep => (keep (x.pool-1) (by omega)).trans radix) wide old fit
  apply Tally.cpu place.left init
  have big : a.n+1 ≤ (a.n+1)*((a.m+a.n)*r) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) hr)
  have off := (room x big (by omega)).2
  obtain ⟨u',countRun,ledger,keep,rem⟩ := initCounts_spec (x := x) h.header off fit h.rows closed cap
  have pre (i) (hi : x.pool-1 ≤ i) : u'.mem i = y.mem i := rem i (by omega)
  have fresh : State src x (active a.n) Fin.succ (Elim.initial L) ∅ L u' := by
    have hd := h.header.keep (t := u') (fun j hj => keep j
      ((show ∀ j : Reg, HighReg j → Safe j by decide) j hj))
    refine ⟨hd,⟨hd.one,(keep 2 (by decide)).trans h.pool.size,(keep 4 (by decide)).trans h.pool.base,
      fun j => (pre _ (by omega)).trans (h.pool.labels j),h.pool.inj,h.pool.mem⟩,
      h.rows.keep (by have := h.history; omega) (fun j lo _ => pre j (by change x.rows ≤ j at lo; omega)),
      fun j => (pre _ (by omega)).trans (h.marked j),
      h.packed.keep (by have := h.draws; omega) (fun j lo _ => pre j (by change x.factor ≤ j at lo; omega)),
      (pre _ le_rfl).trans h.tape,h.edges,h.fresh,h.ground,h.history,h.draws⟩
  apply Tally.cpu place.right.left countRun
  apply loop_spec fresh space (le_refl _) cap fit ledger off allow place.right.right.left f
  intro z d b endState path _ pay
  obtain ⟨t,F,pack,rep,stored,ret,_,_⟩ := Radix.pack_spec (a := a) (r := r)
    endState.header endState.packed endState.cap fit
  have off : x.tickets = Radix.place a r+1+1 := rfl
  change x.high < 2^src.width at fit
  unfold Radix.place at off
  have len := rep.length.trans endState.cap
  apply Tally.cpu place.right.right.right pack
  have post := done z F t rep path (result_slice ret stored (by omega))
  rw [show pc+builder.size = pc+Radix.initializeRows.size+initCounts.size+loop.size+Radix.pack.size by
    simp [builder,Flat.Block.size,add_assoc]] at post
  have p : potential L (Elim.active a.n) ≤ 2*L.length := handshake L _
  change b+credit src (Elim.initial L) ≤
    19*potential L (Elim.active a.n)+loopTime src l a.n z.1 z.2 at pay
  change Tally _ _ _ _ _ _ _ (c+a.n*l+2*(z.1.draws-0)) _
  rw [Nat.sub_zero]
  exact post.mono (by
    simp only [work,fixed,overhead,loopTime,credit,Elim.initial,Nat.add_mul] at pay cap ⊢
    omega) le_rfl

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot
