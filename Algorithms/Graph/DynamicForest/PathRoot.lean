import Algorithms.Graph.DynamicForest.Theory.Replay
import Algorithms.Structures.Sequence.PathTop

/-! Read the root of an exposed forest path from the same memory that
stores the path index. The vertex address given to the RAM is the
address of its leaf, independent of the current preferred path. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest
open RAMLib.Sequence RAMLib.Algebraic.PathNode RAMLib.Algebraic.PathLookup
open Cslib.GenericRAM

variable {V : Type} {a : Layout V} {s : Machine} {p D : V → V → Prop}
    {w b n : ℕ} {f : V → ℝ} {x : V} {e : Exposure V}

def InMemory (a : Layout V) (s : Machine) : Rope V → Prop
  | .empty => True
  | .full r => Lives a s r.tree

variable [Fintype V]

theorem Accessed.root_read (out : Accessed p D f x e n)
    (forest : Rooted p) (pref : Preferred p D) (size : Fintype.card V < 2^b)
    (bank : Bank w b a e.store.guide s) (data : InMemory a s e.path)
    (focus : s.regs 18 = .inl (a.addr 0 x)) :
    ∃ t y, ExecWithin w top s t (28*b+6) ∧ t.mem = s.mem ∧
      Bank w b a e.store.guide t ∧ t.regs 16 = .inl (a.addr 0 y) ∧
      e.path.last? = some y ∧ Above p x y ∧ IsRoot p y := by
  obtain ⟨y,last,rt⟩ := out.root
  have sub := pref.expose forest x
  have mem := List.mem_of_mem_head? out.start
  have reach := sub.lift (out.record.path.before mem ((Rope.last_spec _).trans last))
  have len := out.record.fit sub forest size
  have index := out.record.holds.index
  cases eq : e.path with
  | empty => simp [eq] at mem
  | full r =>
    rw [eq] at data len mem index last
    obtain ⟨t,run,ready,atY,frame⟩ := top_spec (x := r.tree) bank len index data mem focus
    have key : r.tree.val.last = y := Option.some.inj last
    rw [key] at atY
    exact ⟨t,y,run,frame,ready,atY,last,reach,rt⟩

theorem Index.Valid.exposed_root {idx : Index V} (ok : idx.Valid p D f) (h : Rooted p)
    (size : Fintype.card V < 2^b) (x : V)
    (bank : Bank w b a (expose idx.up b (Fintype.card V) idx.paths x).store.guide s)
    (data : InMemory a s (expose idx.up b (Fintype.card V) idx.paths x).path)
    (focus : s.regs 18 = .inl (a.addr 0 x)) :
    let z := expose idx.up b (Fintype.card V) idx.paths x
    ∃ t y, ExecWithin w top s t (28*b+6) ∧ t.mem = s.mem ∧
      Bank w b a z.store.guide t ∧ t.regs 16 = .inl (a.addr 0 y) ∧
      z.path.last? = some y ∧ Above p x y ∧ IsRoot p y :=
  (expose_spec h ok.pref ok.paths size ok.parent x).root_read h ok.pref size bank data focus

end GraphAlgorithms.DynamicForest
