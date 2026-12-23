import Algorithms.Graph.DynamicForest.Theory.Replay
import Algorithms.Structures.Sequence.PathTail

/-! One preferred-child change, from the new attachment point to the next parent. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest.Machine
open Classical RAMLib.Sequence RAMLib.Algebraic.PathNode RAMLib.Algebraic.PathLookup
open RAMLib.Algebraic.Spine RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} {a : Layout V} {s t : RAMLib.Algebraic.Spine.State} {P D : V → V → Prop}
    {w b p n : ℕ} {f : V → ℝ} {v x : V} {A : Shelf V} {r : Rope V} {up : V → Option V}

structure Stored (w b : ℕ) (a : Layout V) (p : ℕ) (up : V → Option V) (A : Shelf V)
    (s : RAMLib.Algebraic.Spine.State) : Prop where
  live : Live w b a A s p
  space : SpaceForLinks w b a p
  links : Links a p up s

structure AtTop (w b : ℕ) (a : Layout V) (p : ℕ) (up : V → Option V) (A : Shelf V)
    (s : RAMLib.Algebraic.Spine.State) (r : Rope V) (v : V) : Prop
    extends Stored w b a p up A s where
  last : r.last? = some v
  root : s.regs 39 = .inl (rootAddr a r)
  key : s.regs 16 = .inl (a.addr 0 v)
  next : s.regs 18 = .inl (ref a (up v))

def step : Code real 40 := .seq splice advance

def stepCost (b : ℕ) := spliceCost b + (21*b+5)

variable [Fintype V]

theorem step_spec (h : Rooted P) (d : Preferred P D) (cover : Covers A D f)
    (size : Fintype.card V < 2^b) (prev : Record A D f r)
    (parent : ∀ ⦃u⦄, r.keys.getLast? = some u → P u v)
    (stored : Stored w b a p up A s) (input : s.regs 18 = .inl (a.addr 0 v))
    (ptr : s.regs 39 = .inl (rootAddr a r)) :
    let (B,z) := A.splice b v r
    ∃ t y, ExecWithin w step s t (stepCost b) ∧ AtTop w b a p up B t z y ∧
      ∀ j ≥ p+4*b, t.mem j = s.mem j := by
  let l := (A.fetch b v).1
  obtain ⟨old,ls,rs,eq,_⟩ := cover.find v d h size
  change l.items = _ at eq
  have mem : v ∈ l.keys := by simp [Rope.keys,eq]
  have sep := old.separate prev d h size mem parent
  have nd : (r.keys ++ l.keys).Nodup := List.nodup_append.mpr
    ⟨prev.path.nodup d h,old.path.nodup d h,fun x hx y hy e => sep y hy (e ▸ hx)⟩
  obtain ⟨u,run,live,saved,_,frame⟩ := stored.live.splice_run old.holds prev.holds eq
    input ptr nd (nd.length_le_card.trans_lt size)
  obtain ⟨_,path,ys,keys⟩ := cover.rewire d h size prev v parent
  let z := (A.splice b v r).2
  have endPt : ∃ y, z.last? = some y := by
    rw [← Rope.last_spec]
    cases last : z.keys.getLast? with
    | none =>
      have e := List.getLast?_eq_none_iff.mp last
      change z.keys = _ at keys
      simp [keys] at e
    | some y => exact ⟨y,rfl⟩
  obtain ⟨y,last⟩ := endPt
  have short : Sized b z := by
    rw [Sized,Rope.keys,List.length_map]
    exact path.fit (d.patch v parent) h size
  have links := stored.links.keep stored.space frame
  obtain ⟨t,e,ok,here,nxt,keep,same⟩ := advance_spec live path.holds short saved last stored.space links
  exact ⟨t,y,run.seq e,⟨⟨ok,stored.space,links.keep stored.space (fun j _ => congrFun same j)⟩,
    last,keep.trans saved,here,nxt⟩,fun j hj => (congrFun same j).trans (frame j hj)⟩

end GraphAlgorithms.DynamicForest.Machine
