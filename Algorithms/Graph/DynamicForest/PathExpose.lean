import Algorithms.Graph.DynamicForest.PathLoop

/-! Expose a forest path from a leaf address. The loop returns both the new path pointer and the root vertex. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest.Machine
open Classical RAMLib.Sequence RAMLib.Algebraic.PathNode RAMLib.Algebraic.PathLookup
open RAMLib.Algebraic.Spine RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} {a : Layout V} {s t : RAMLib.Algebraic.Spine.State} {P D : V → V → Prop}
    {w b p n : ℕ} {f : V → ℝ} {v x : V} {A : Shelf V} {r : Rope V} {up : V → Option V}

def accessPath : Code real 40 :=
  .seq (.op (.copy 39 0)) (.seq step climbLoop)

def workspace (b p : ℕ) := p + 4*b + 2*stepCost b + 3

variable [Fintype V] {idx : Index V}

theorem accessPath_spec (h : Rooted P) (ok : idx.Valid P D f)
    (size : Fintype.card V < 2^b)
    (stored : Stored w b a p idx.up idx.paths s) (input : s.regs 18 = .inl (a.addr 0 x)) :
    let z := expose idx.up b (Fintype.card V) idx.paths x
    ∃ t y, RAMLib.Clock.Checked w accessPath s t (cost b z.splices) (workspace b p) ∧
      AtTop w b a p idx.up z.store t z.path y ∧ Above P x y ∧ IsRoot P y ∧
      (Index.mk idx.up z.store).Valid P (access P D x) f ∧
      ∀ j ≥ p+4*b, t.mem j = s.mem j := by
  let z := expose idx.up b (Fintype.card V) idx.paths x
  have spec := expose_spec h ok.pref ok.paths size ok.parent x
  have parent : ∀ ⦃u⦄, (Rope.empty : Rope V).keys.getLast? = some u → P u x := by simp
  obtain ⟨g,ready,_⟩ := stored.live.valid
  let init := s.set 39 (.inl 0)
  have live : Live w b a idx.paths init p :=
    stored.live.frame rfl (fun n hn => by simp [init,Data.set,show n ≠ 39 by omega])
  have st : Stored w b a p idx.up idx.paths init := ⟨live,stored.space,stored.links⟩
  have cp := RAMLib.Algebraic.exec_copy (dst := 39)
    (show s.regs 0 = _ from ready.init.setup.zero) (Nat.two_pow_pos w)
  obtain ⟨u,y,run,cur,frame⟩ := step_spec h ok.pref ok.paths size (.empty ..) parent st input rfl
  obtain ⟨cov,path,_⟩ := ok.paths.rewire ok.pref h size (.empty ..) x parent
  obtain ⟨k,top,root⟩ := spec.root
  have done : z.path.last?.bind idx.up = none := by
    change z.path.last? = _ at top
    rw [top,Option.bind_some]
    cases e : idx.up k with
    | none => rfl
    | some v => exact (root v ((ok.parent k v).mp e)).elim
  obtain ⟨t,v,tail,out,_,mem⟩ := climb_run (n := Fintype.card V) h
    (ok.pref.patch x parent) cov size ok.parent path cur done
  have eq : v = k := Option.some.inj (out.last.symm.trans top)
  subst k
  have sub := ok.pref.expose h x
  have above := sub.lift (spec.record.path.before (List.mem_of_mem_head? spec.start)
    ((Rope.last_spec _).trans top))
  refine ⟨t,v,(RAMLib.Clock.Checked.prepend cp.within
    (RAMLib.Clock.Checked.prepend run tail.check)).mono ?_ ?_,out,above,root,
    ⟨ok.parent,spec.covers,sub⟩,fun j hj => (mem j hj).trans (frame j hj)⟩
  · let first := idx.paths.splice b x .empty
    let rest := climb idx.up b (Fintype.card V) first.1 first.2
    change 1 + (stepCost b + cost b rest.splices) ≤ cost b (rest.splices+1)
    unfold cost; rw [Nat.mul_succ]; omega
  rw [Finset.card_range,workspace]; omega

end GraphAlgorithms.DynamicForest.Machine
