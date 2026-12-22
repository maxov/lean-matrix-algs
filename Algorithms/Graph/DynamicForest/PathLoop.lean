import Algorithms.Machine.RAM.Iterations
import Algorithms.Graph.DynamicForest.PathStep

/-! Follow actual parent pointers until the exposed path reaches a forest root. The proof fuel does not appear in the program. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest.Machine
open Classical RAMLib.Sequence RAMLib.Algebraic.PathNode RAMLib.Algebraic.PathLookup
open RAMLib.Algebraic.Spine RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} {a : Layout V} {s t : RAMLib.Algebraic.Spine.State} {P D : V → V → Prop}
    {w b p n : ℕ} {f : V → ℝ} {v x : V} {A : Shelf V} {r : Rope V} {up : V → Option V}

def climbLoop : Code real 40 := .loop (RAMLib.Algebraic.belowLength 0 18) step

def cost (b n : ℕ) := (stepCost b+2)*n+2

def Finished (w b : ℕ) (a : Layout V) (p : ℕ) (up : V → Option V)
    (s : RAMLib.Algebraic.Spine.State) (z : Exposure V) :=
  ∃ t y, RAMLib.Clock.Iterations w (RAMLib.Algebraic.belowLength 0 18) step
      (Finset.range (p+4*b)) (stepCost b) s t z.splices ∧
    AtTop w b a p up z.store t z.path y ∧ up y = none ∧
    ∀ j ≥ p+4*b, t.mem j = s.mem j

theorem stop (cur : AtTop w b a p up A s r v) (done : up v = none) :
    Finished w b a p up s ⟨A,r,0⟩ := by
  obtain ⟨g,ok,_⟩ := cur.live.valid
  have next := cur.next
  rw [done,ref] at next
  have test := RAMLib.Algebraic.wordLt_eval (Nat.two_pow_pos w) (Nat.two_pow_pos w)
    (show s.regs 0 = _ from ok.init.setup.zero) next
  exact ⟨s,v,.stop (test.trans (by simp)),cur,done,fun _ _ => rfl⟩

variable [Fintype V]

theorem climb_run (h : Rooted P) (d : Preferred P D) (cover : Covers A D f)
    (size : Fintype.card V < 2^b) (rep : Represents P up) (prev : Record A D f r)
    (cur : AtTop w b a p up A s r v)
    (done : (climb up b n A r).path.last?.bind up = none) :
    Finished w b a p up s (climb up b n A r) := by
  induction n generalizing A r s v D with
  | zero =>
    rw [climb] at done ⊢
    simp only [cur.last,Option.bind_some] at done
    exact stop cur done
  | succ n ih =>
    rw [climb,cur.last,Option.bind_some] at done ⊢
    cases nex : up v with
    | none =>
      exact stop cur nex
    | some x =>
      simp only [nex,Exposure.add] at done ⊢
      have edge := (rep v x).mp nex
      have parent : ∀ ⦃u⦄, r.keys.getLast? = some u → P u x := by
        intro u e
        rw [Rope.last_spec,cur.last] at e
        exact Option.some.inj e ▸ edge
      have ptr : s.regs 18 = .inl (a.addr 0 x) := by rw [cur.next,nex,ref]
      obtain ⟨u,y,e,atY,frame⟩ := step_spec h d cover size prev parent cur.toStored ptr cur.root
      obtain ⟨next,recY,_⟩ := cover.rewire d h size prev x parent
      obtain ⟨t,z,tail,out,top,mem⟩ := ih (d.patch x parent) next recY atY done
      obtain ⟨g,ok,_⟩ := cur.live.valid
      have fit : a.addr 0 x < 2^w := cur.space.bound (some x)
      have test := RAMLib.Algebraic.wordLt_eval (Nat.two_pow_pos w) fit
        (show s.regs 0 = _ from ok.init.setup.zero) ptr
      have pos : 0 < a.addr 0 x := a.positive.trans_le (Nat.le_add_right _ _)
      refine ⟨t,z,.step (test.trans (by simp [pos])) e ⟨by simp,?_⟩ tail,out,top,
        fun j hj => (mem j hj).trans (frame j hj)⟩
      intro j outside
      exact frame j (Nat.le_of_not_gt (fun h => outside (Finset.mem_range.mpr h)))

end GraphAlgorithms.DynamicForest.Machine
