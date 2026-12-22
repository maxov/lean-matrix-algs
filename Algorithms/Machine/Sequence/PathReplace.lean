module
public import Algorithms.Foundations.Sequence.Singleton
public import Algorithms.Machine.Sequence.PathShelf
public import Algorithms.Machine.Sequence.PathTag

/-! Assign a new weight to an isolated leaf. All cached values change through the usual range shift. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine PathCut
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}
variable {v : α} {d : ℝ} {ls rs : List (α × ℝ)}
variable {k : ℝ} {A : Shelf α}

def replace : Code real 40 :=
  .seq (measure 39) <| .seq (.op (.alu .sub 14 ![32,9])) (call (push 3))

theorem Live.replace_run [DecidableEq α] (live : Live w b a A s p)
    (hr : A.Holds (Rope.pack (Tree.leaf (v,d)))) (len : 1 < 2^b)
    (ptr : s.regs 39 = .inl (a.addr 0 v)) (val : s.regs 32 = .inr k) :
    ∃ t, Exec w replace s t 25 ∧ Live w b a (A.replace v k) t p ∧ t.regs 39 = s.regs 39 ∧
      ∀ j ≥ p+4*b, t.mem j = s.mem j := by
  obtain ⟨g,ok,store⟩ := live.valid
  let r := Rope.pack (Tree.leaf (v,d))
  have sz : Sized b r := len
  have res := store.read hr sz
  obtain ⟨u,e,out⟩ := measure_spec (x := Tree.leaf (v,d)) (i := 39) ok res.held len ptr
  have value : u.regs 9 = .inr d := out.value
  have sub := exec_sub (dst := 14) (w := w) ((out.fixed 32 (by decide)).trans val) value
  let y := u.set 14 (.inr (k-d))
  have ready : Ready w b a g y := sameRegs out.ready rfl
    (fun i hi => by simp [y,Data.set,show i ≠ 14 by omega])
  obtain ⟨t,run,bank,h,keep,ed⟩ := push_root (d := k-d) ready (res.frame out.mem) sz out.ptr rfl
  have eff : Effect a b [v] g g s t p (p+4*b) :=
    (Effect.same (s := s) (t := y) out.mem).trans (.ofEdits ed)
  have eq : r.shift (k-d) = Rope.pack (Tree.leaf (v,k)) := by
    apply Rope.of_singleton
    simp [r,offset,add_sub_cancel]
  change Resident a g t (r.shift (k-d)) at h
  rw [eq] at h
  obtain ⟨stored,other⟩ := Shelf.replace_spec A v k
  have coverage : Stores a b g t (A.replace v k) := by
    refine store.update eff other (fun x hx => ⟨r,hx,hr,sz,List.Subset.refl _⟩) ?_
    exact fun x hx => ⟨Rope.pack (Tree.leaf (v,k)),hx,stored,len,h⟩
  exact ⟨t,e.seq (sub.seq run),⟨⟨g,bank,coverage⟩,(keep 24 (by decide)).trans
    ((out.fixed 24 (by decide)).trans live.stack),live.low,live.room⟩,
    (keep 39 (by decide)).trans (out.fixed 39 (by decide)),
    fun j hj => eff.upper j (live.low.trans (by omega)) hj⟩

end RAMLib.Algebraic.PathStore
