import Algorithms.Graph.Congestion.Theory.Subtract
import Algorithms.Graph.DynamicForest.PathSeed

/-! A budgeted path subtraction with all induced cuts. Its only work list input is the starting vertex. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest.Machine
open Classical RAMLib.Sequence RAMLib.Algebraic.PathNode RAMLib.Algebraic.PathLookup
open RAMLib.Algebraic.Spine RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} {a : Layout V} {s t : RAMLib.Algebraic.Spine.State} {P D : V → V → Prop}
    {w b p n : ℕ} {f : V → ℝ} {v x : V} {A : Shelf V} {r : Rope V} {up : V → Option V}
variable {idx : Index V} {z z' : Bank} {k : ℝ} {e : Exposure V}
open RAMLib.Algebraic (belowLength wordLt_eval)
variable {base o : ℕ} {xs : List V} {u y : V}
variable {stop : ℕ} {c : Cleaned V} {m : Bank}

open GraphAlgorithms.Congestion.Network

def subtract : Code real 45 := .seq seed cleanup

def subtractCost (b queries splices : ℕ) :=
  adjustCost b + 25 + (adjustCost b + 44)*queries + (stepCost b+2)*splices

structure Subtracted (w b : ℕ) (a : Layout V) (p base o : ℕ) (z : Bank) (r : Reduction V)
    (t : Bank) : Prop where
  run : ExecWithin w subtract z t (subtractCost b r.checks r.splices)
  work : Work w b a p base (o+1+r.removed.length) r.index t []
  amount : t.mem o = .inr r.amount
  cuts : OutputsSlice t.mem (o+1) (r.removed.map (leaf a))
  count : r.checks = 1+2*r.removed.length
  unique : r.removed.Nodup
  frame : ∀ j, endLinks a p ≤ j → (j < base ∨ o+1+r.removed.length ≤ j) → t.mem j = z.mem j

variable [Fintype V]

theorem subtract_spec (h : Work w b a p base o idx z [])
    (root : Rooted P) (ok : idx.Valid P D f) (size : Fintype.card V < 2^b)
    (positive : ∀ ⦃x y⦄, P x y → 0 < f x)
    (input : z.regs 18 = .inl (a.addr 0 x)) (cap : z.regs 40 = .inr k)
    (room : base+1+Fintype.card V ≤ o) (fit : o+1+Fintype.card V < 2^w) :
    ∃ t, Subtracted w b a p base o z (subtractPath idx b (Fintype.card V) x k) t := by
  let e := idx.view b (Fintype.card V) x
  let q := capBy k (drain e k).before
  let g := shifted P x f (-q)
  let c := clean b (Fintype.card V) (1+2*Fintype.card V) (idx.drained e k) [x]
  obtain ⟨m,run,work,amt,mem⟩ := h.seed root ok size input cap (by omega) (by omega)
  obtain ⟨valid,best,_⟩ := ok.drain root size x k
  obtain ⟨pos,cover⟩ := best.residual positive k
  have count := Finset.card_le_univ (zeros P g)
  have math := clean_path size root valid pos cover
  obtain ⟨t,out⟩ := cleanup_spec (n := 1+2*Fintype.card V) (stop := o) (f := g)
    work root valid size pos cover (by simp; omega) (by simp; omega) (by omega) (by omega)
  have low := h.sep
  refine ⟨t,⟨(run.seq out.run).mono ?_,out.work,
    (out.frame o (by omega) (by omega) (by omega)).trans amt,out.cuts,math.queries,math.unique,?_⟩⟩
  · change sendCost b e.splices + 4 + cleanupCost b c.queries c.splices ≤
      subtractCost b c.queries (e.splices + c.splices)
    unfold sendCost cost cleanupCost subtractCost
    rw [Nat.mul_add (stepCost b+2)]
    omega
  intro j lo far
  change j < base ∨ o+1+c.removed.length ≤ j at far
  exact (out.frame j lo (by omega) (by change j < o+1 ∨ o+1+c.removed.length ≤ j; omega)).trans
    (mem j lo (by omega) (by omega))

theorem subtract_indexed {E : Type} [Fintype E] {G : GraphAlgorithms.Congestion.Network V E}
    {flow : E → ℝ} {F : Finset E} (h : Work w b a p base o idx z [])
    (forest : G.Forest flow F) (ok : G.Indexed flow F idx D) (size : Fintype.card V < 2^b)
    (input : z.regs 18 = .inl (a.addr 0 x)) (cap : z.regs 40 = .inr k)
    (room : base+1+Fintype.card V ≤ o) (fit : o+1+Fintype.card V < 2^w) :
    ∃ t, Subtracted w b a p base o z (subtractPath idx b (Fintype.card V) x k) t := by
  obtain ⟨cost,valid,weights⟩ := ok.holds
  apply subtract_spec h forest.rooted valid size _ input cap room fit
  rintro _ _ ⟨i,m,rfl,rfl⟩
  rw [weights i m]
  exact abs_pos.mpr ((mem_live _ _).mp (forest.sub m))

end GraphAlgorithms.DynamicForest.Machine
