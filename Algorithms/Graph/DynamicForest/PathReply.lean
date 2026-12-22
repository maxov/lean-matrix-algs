import Algorithms.Graph.DynamicForest.PathStream

/-! Return the pre-edit root for the event and preserve every unread request and earlier answer. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest.Machine
open RAMLib.Registers
open Classical RAMLib.Sequence RAMLib.Algebraic.PathNode RAMLib.Algebraic.PathLookup
open RAMLib.Algebraic.Spine RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} {a : Layout V} {s t : RAMLib.Algebraic.Spine.State} {P D : V → V → Prop}
    {w b p n : ℕ} {f : V → ℝ} {v x : V} {A : Shelf V} {r : Rope V} {up : V → Option V}
variable {idx : Index V} {e : Event V} {es : List (Event V)}
variable {z u : Bank} {i stop o : ℕ}

def send : Code real 45 := RAMLib.Algebraic.Record.emit 44 1 [16]

def body : Code real 45 := .seq read (.seq event send)

variable [Fintype V]

theorem Stream.body_spec (stream : Stream w b a p idx z i stop o (e::es))
    (h : Rooted P) (ok : idx.Valid P D f) (size : Fintype.card V < 2^b) :
    let out := expose idx.up b (Fintype.card V) idx.paths e.focus
    ∃ t, ExecWithin w body z t (cost b out.splices+13) ∧
      Stream w b a p ⟨e.update idx.up,out.store⟩ t (i+3) stop (o+1) es ∧
      t.mem o = .inl (ref a out.path.last?) ∧
      ∀ j, endLinks a p ≤ j → j ≠ o → t.mem j = z.mem j := by
  obtain ⟨y,load,tail,req,mem⟩ := stream.read_spec
  obtain ⟨u,run,out⟩ := event_spec h ok size tail.stored req
  have bound := stream.fit
  rw [List.length_cons] at bound
  have dst := (out.keep 44 (by decide)).trans tail.ws
  have addr := out.stored.space.bound (expose idx.up b (Fintype.card V) idx.paths e.focus).path.last?
  obtain ⟨t,emit,last,cell,regs,same⟩ := RAMLib.Algebraic.Record.emit_spec (w := w) [16] dst
    out.stored.one (by decide) (by decide) (by simp; omega)
    (by rw [List.map_singleton,out.answer] : [16].map u.regs =
      [.inl (ref a (expose idx.up b (Fintype.card V) idx.paths e.focus).path.last?)])
    (by simp [RAMLib.Algebraic.Record.Valid,admissible,addr])
  have sep := tail.sep
  have count := tail.count
  have order := tail.order
  have fr (j) (lo : endLinks a p ≤ j) (ne : j ≠ o) : t.mem j = y.mem j :=
    (same j (by simp; omega)).trans (out.mem j lo)
  refine ⟨t,(load.within.seq (run.seq emit.within)).mono (by simp; omega),
    ⟨out.stored.external (fun j hj => same j (.inl (by omega))) (fun k hk => regs k (by omega)),
      ?_,(regs 42 (by decide)).trans ((out.keep 42 (by decide)).trans tail.rs),
      (regs 43 (by decide)).trans ((out.keep 43 (by decide)).trans tail.endAt),last,count,sep,
      by omega,by omega⟩,cell.1,?_⟩
  · intro j hj
    have lt := hj
    rw [requests_length] at lt
    exact (fr _ (by omega) (by omega)).trans (tail.input j hj)
  intro j lo ne
  exact (fr j lo ne).trans (congrFun mem j)

end GraphAlgorithms.DynamicForest.Machine
