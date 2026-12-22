import Algorithms.Graph.DynamicForest.PathWork

/-! When a zero edge is found, save its parent for another search, report its child, and cut it. -/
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

def schedule : Code real 45 :=
  .seq (RAMLib.Algebraic.Record.emit 43 1 [18]) <|
  .seq (RAMLib.Algebraic.Record.emit 44 1 [16]) <|
  .seq (.op (.copy 40 16)) (.op (.copy 41 0))

theorem Work.schedule (h : Work w b a p base o idx z xs)
    (child : z.regs 16 = .inl (a.addr 0 u)) (parent : z.regs 18 = .inl (a.addr 0 v))
    (room : base + xs.length < o) (fit : o+1 < 2^w) :
    ∃ t, Exec w Machine.schedule z t 6 ∧ Work w b a p base (o+1) idx t (v::xs) ∧
      Request a (.cut u v) t ∧ t.mem o = leaf a u ∧
      ∀ j, j ≠ base+xs.length → j ≠ o → t.mem j = z.mem j := by
  have lc : a.addr 0 u < 2^w := h.stored.space.bound (some u)
  have lp : a.addr 0 v < 2^w := h.stored.space.bound (some v)
  obtain ⟨y,e,stack,fr⟩ := h.stack.push (w := w) (x := v) (i := 18) h.stored.one (by decide) (by decide)
    parent (by omega) (by simp [leaf,admissible,lp])
  have key := (fr.reg 16 (by decide)).trans child
  obtain ⟨m,ex,last,cell,keep,mem⟩ := RAMLib.Algebraic.Record.emit_spec [16]
    ((fr.reg 44 (by decide)).trans h.out) ((fr.reg 1 (by decide)).trans h.stored.one)
    (by decide) (by decide) fit (by simp [key] : [16].map y.regs = [.inl (a.addr 0 u)])
    (by simp [RAMLib.Algebraic.Record.Valid,admissible,lc])
  let t := (m.set 40 (.inl (a.addr 0 u))).set 41 (.inl 0)
  have cp := RAMLib.Algebraic.exec_copy (dst := 40) ((keep 16 (by decide)).trans key) lc
  have zero : m.regs 0 = .inl 0 :=
    (keep 0 (by decide)).trans ((fr.reg _ (by decide)).trans h.stored.zero)
  have unchanged (i : Fin 45) (hi : i ≠ 40) (hj : i ≠ 41) (hk : i ≠ 44) :
      t.regs i = y.regs i := by simp [t,Data.set,hi,hj,keep i hk]
  have rest (j : ℕ) (lo : j ≠ base+xs.length) (hi : j ≠ o) : t.mem j = z.mem j :=
    (mem j (by simp; omega)).trans (fr.mem j lo)
  have low := h.sep
  refine ⟨t,e.seq (ex.seq (cp.seq (RAMLib.Algebraic.exec_copy (a := 0) (n := 0) (by exact zero)
    (Nat.two_pow_pos w)))),⟨h.stored.external (fun j hj => rest j (by omega) (by omega)) ?_,
    stack.keep (unchanged 43 (by decide) (by decide) (by decide)) ?_,
    (unchanged 42 (by decide) (by decide) (by decide)).trans
      ((fr.reg _ (by decide)).trans h.start),last,low⟩,⟨?_,rfl,rfl⟩,cell.1,rest⟩
  · exact fun i hi => (unchanged i (by omega) (by omega) (by omega)).trans (fr.reg i (by simp; omega))
  · intro j lo hi
    rw [List.length_cons] at hi
    exact mem j (.inl (by omega))
  exact (unchanged 18 (by decide) (by decide) (by decide)).trans ((fr.reg _ (by decide)).trans parent)

def remove : Code real 45 := .seq schedule event

variable [Fintype V]

theorem Work.remove (h : Work w b a p base o idx z xs) (root : Rooted P)
    (ok : idx.Valid P D f) (size : Fintype.card V < 2^b)
    (child : z.regs 16 = .inl (a.addr 0 u)) (parent : z.regs 18 = .inl (a.addr 0 v))
    (room : base + xs.length < o) (fit : o+1 < 2^w) :
    let c := idx.change b (Fintype.card V) (.cut u v)
    ∃ t, ExecWithin w Machine.remove z t (cost b c.2+11) ∧
      Work w b a p base (o+1) c.1 t (v::xs) ∧ t.mem o = leaf a u ∧
      ∀ j, endLinks a p ≤ j → j ≠ base+xs.length → j ≠ o → t.mem j = z.mem j := by
  obtain ⟨m,go,next,req,key,mem⟩ := h.schedule child parent room fit
  obtain ⟨t,run,out⟩ := event_spec root ok size next.stored req
  have lo := h.sep
  refine ⟨t,(go.within.seq run).mono ?_,next.frame out.stored out.keep out.mem,
    (out.mem o (by omega)).trans key,fun j hj a b => (out.mem j hj).trans (mem j a b)⟩
  simp only [Index.change,Index.view]
  omega

end GraphAlgorithms.DynamicForest.Machine
