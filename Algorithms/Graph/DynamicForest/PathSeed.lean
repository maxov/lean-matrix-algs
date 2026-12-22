import Algorithms.Graph.DynamicForest.PathClear

/-! Seed the cleanup stack before exposure and output the amount before reporting its cuts. -/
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

def seed : Code real 45 :=
  .seq (RAMLib.Algebraic.Record.emit 43 1 [18]) <|
  .seq drainPath (RAMLib.Algebraic.Record.emit 44 1 [34])

variable [Fintype V]

theorem Work.seed (h : Work w b a p base o idx z [])
    (root : Rooted P) (ok : idx.Valid P D f) (size : Fintype.card V < 2^b)
    (input : z.regs 18 = .inl (a.addr 0 x)) (cap : z.regs 40 = .inr k)
    (room : base < o) (fit : o+1 < 2^w) :
    let e := idx.view b (Fintype.card V) x
    ∃ t, ExecWithin w Machine.seed z t (sendCost b e.splices+4) ∧
      Work w b a p base (o+1) (idx.drained e k) t [x] ∧
      t.mem o = .inr (capBy k (drain e k).before) ∧
      ∀ j, endLinks a p ≤ j → j ≠ base → j ≠ o → t.mem j = z.mem j := by
  have bd : a.addr 0 x < 2^w := h.stored.space.bound (some x)
  obtain ⟨m,push,stack,fr⟩ := h.stack.push (x := x) (i := 18) (w := w) h.stored.one
    (by decide) (by decide) input (by simp; omega) (by simp [leaf,admissible,bd])
  have st := h.stored.external (u := m) (fun j hj => fr.mem j (by
    change j ≠ base
    exact ne_of_lt (hj.trans_le h.sep))) (fun i hi => fr.reg i (by simp; omega))
  obtain ⟨u,ex,sent⟩ := drainPath_spec root ok size st
    ((fr.reg 18 (by decide)).trans input) ((fr.reg 40 (by decide)).trans cap)
  let e := idx.view b (Fintype.card V) x
  let q := capBy k (drain e k).before
  have value : u.regs 34 = .inr q := sent.result.amount
  have dst := (sent.keep 44 (by decide)).trans ((fr.reg 44 (by decide)).trans h.out)
  obtain ⟨t,emit,last,cell,keep,mem⟩ := RAMLib.Algebraic.Record.emit_spec [34] dst sent.stored.one
    (by decide) (by decide) fit (by rw [List.map_singleton,value] : [34].map u.regs = [.inr q])
    (by simp [RAMLib.Algebraic.Record.Valid,admissible])
  have sep := h.sep
  have lower : p+4*b ≤ endLinks a p :=
    (Nat.add_le_add_left (st.space.sep x) p).trans (link_below a p x).le
  have outside (j) (lo : endLinks a p ≤ j) (ne : j ≠ o) : t.mem j = m.mem j :=
    (mem j (by simp; omega)).trans (sent.mem j (lower.trans lo))
  refine ⟨t,(push.within.seq (ex.seq emit.within)).mono (by simp; omega),
    ⟨sent.stored.external (fun j hj => mem j (.inl (by omega))) (fun i hi => keep i (by omega)),
      stack.keep ((keep 43 (by decide)).trans (sent.keep 43 (by decide))) ?_,
      (keep 42 (by decide)).trans ((sent.keep 42 (by decide)).trans
        ((fr.reg _ (by decide)).trans h.start)),last,sep⟩,cell.1,?_⟩
  · intro j lo hi
    simp only [List.length_singleton] at hi
    exact outside j (by omega) (by omega)
  exact fun j lo hb ho => (outside j lo ho).trans (fr.mem j hb)

end GraphAlgorithms.DynamicForest.Machine
