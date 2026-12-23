module
public import Algorithms.Structures.Sequence.PathMeasure

/-! Apply a lazy range update to an indexed root. Its address and all parent pointers stay fixed. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine PathCut
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}
variable {v : α} {d : ℝ} {ls rs : List (α × ℝ)}

theorem root_shift (a : Layout α) (r : Rope α) (d : ℝ) :
    rootAddr a (r.shift d) = rootAddr a r := by
  cases r <;> simp [Rope.shift,Rope.pack,rootAddr,Spine.address]

theorem push_root {c : Chunk α} (ok : Ready w b a g s)
    (tree : Resident a g s (.full c)) (len : Sized b (.full c))
    (ptr : s.regs 3 = .inl (Spine.address a c.tree)) (delta : s.regs 14 = .inr d) :
    ∃ t, Exec w (call (push 3)) s t 11 ∧ Ready w b a g t ∧
      Resident a g t ((Rope.full c).shift d) ∧ preserved s t ∧
      Edits a b c.tree.keys g g (view s) (view t) := by
  have tags : Tags a (view s) d := ⟨ok.base,ok.init.setup.one,delta,ok.init.setup.zero⟩
  have full : Holds a g s c.tree := tree.held
  obtain ⟨u,run,h,out⟩ := push_spec ok.arena len.height tags full.lives (i := 3) ptr
  obtain ⟨t,e,eq,keep⟩ := invoke run
  subst u
  have bank : Ready w b a g t :=
    ⟨⟨ok.init.space,⟨(out.regs 0 (by decide)).trans ok.init.setup.zero,
      (out.regs 1 (by decide)).trans ok.init.setup.one,(out.regs 2 (by decide)).trans ok.init.setup.step,
      (out.regs 12 (by decide)).trans ok.init.setup.pos⟩,(out.regs 22 (by decide)).trans ok.init.base,
      after ok.init.table out.rest⟩,ok.arena,(out.regs 20 (by decide)).trans ok.base⟩
  have live : Holds a g t (c.tree.shift d) := ⟨h,by simpa using full.inner⟩
  exact ⟨t,e,bank,⟨live,tree.index.shift d⟩,keep,fun _ _ _ => rfl,fun n _ => out.outside n,
    fun j hj => out.rest j (by unfold limit Layout.buffer at hj; omega)⟩

end RAMLib.Algebraic.PathStore
