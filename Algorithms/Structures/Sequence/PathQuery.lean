module
public import Algorithms.Structures.Sequence.PathInstall

/-! A lookup following a batch of edits. The query leaf's address
immediately follows the last triple. No register reset by the caller
is needed between the two loops. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathLookup
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence

def loadQuery : Code real 7 :=
  .seq (.op (.load 2 3)) (.op (.copy 3 0))

def applyQuery : Code real 7 := .seq applyWrites (.seq loadQuery walk)

variable {α : Type} {w b p : ℕ} {a : Layout α} {s t : State} {g : Guide α}
    {us : Log α} {x : α}

theorem load_spec (h : Head s p p) (fit : p < 2^w)
    (value : s.mem p = .inl (a.addr 0 x)) (room : a.addr 0 x < 2^w) :
    ∃ t, Exec w loadQuery s t 2 ∧ At t (a.addr 0 x) 0 ∧ t.mem = s.mem := by
  exact ⟨_,(exec_read h.ptr value fit (decide_eq_true room)).seq
    (exec_copy (n := 0) (by exact h.zero) (by omega)),⟨h.zero,h.one,rfl,rfl⟩,rfl⟩

theorem query [DecidableEq α] {h i : ℕ} {r : Tree α h}
    (init : Prepared w b a g us s) (run : Installed w b a g us s t)
    (short : us.length ≤ capacity b)
    (value : s.mem (a.buffer b + 3*us.length) = .inl (a.addr 0 x))
    (ok : Guide.Root (g.run us) r) (len : r.items.length < 2^b)
    (pos : r.keys[i]? = some x) :
    ∃ u, Exec w applyQuery s u (12*us.length+2 + (2+(7*(h+1)+2))) ∧
      At u 0 i ∧ u.regs 4 = .inl (a.addr h r.key) ∧
      Stored w b a.addr (g.run us) u ∧
      ∀ j, j < a.start ∨ a.buffer b ≤ j → u.mem j = s.mem j := by
  have lim := init.space.room
  have depth := Rope.height_lt r len
  have bound := (run.table.range 0 (by omega) x).2
  have same := run.frame (a.buffer b + 3*us.length) (.inr (Nat.le_add_right _ _))
  obtain ⟨d,load,start,mem⟩ := load_spec (w := w) run.cursor (by omega) (same.trans value) (by omega)
  obtain ⟨u,find,last,root,m⟩ := locate (run.table.frame mem) ok len init.space.wide pos start
  exact ⟨u,run.run.seq (load.seq find),last,root,run.table.frame (m.trans mem),
    fun j hj => (congrFun (m.trans mem) j).trans (run.frame j hj)⟩

end RAMLib.Algebraic.PathLookup
