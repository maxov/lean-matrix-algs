module
public import Algorithms.Machine.Randomness.Online.Weighted.Search

/-! Check whether the candidate covers the right endpoint of the cell.
The same check works after a fast indexed lookup or a linear scan. -/
@[expose] public section
namespace RAMLib.Online.Weighted
open Cslib GenericRAM.Algebraic RAMLib.Algebraic Flat Random
noncomputable section
variable {s : Source} {x y : Data 24} {d p D : ℕ} {w : Fin d → ℝ}

def check : CPU 24 := .seq (loadAt 12 12 6 8) (.op (.alu .mul 13 ![11,7]))
def more : GenericRAM.Cond real 24 := .test .lt ![12,13]
def sampler (fast : CPU 24) : Locator 24 :=
  ⟨17,.seq fast check,more,.seq again check⟩

structure Ready (s : Source) (x : Data 24) (j : Fin D) (y : Data 24) : Prop where
  frame : Scratch x y
  low : y.regs 10 = .inr (point j)
  high : y.regs 11 = .inr (edge j)
  enter : more.eval s.width y = some true

structure Result (s : Source) (x : Data 24) (i : Fin d) (y : Data 24) : Prop where
  frame : Scratch x y
  idx : y.regs 8 = .inl i.val
  exit : more.eval s.width y = some false

theorem check_spec (h : Input s p w x) (j : Fin D) (found : Found h j y) :
    ∃ z, GenericRAM.Exec s.width check y z 3 ∧
      (h.law.certify j).elim (Ready s x j z) (fun i => Result s x i z) := by
  have hy := h.keep found.frame
  let i := h.law.draw j
  let u := cumulative w (i.val+1)
  let v := edge j * ∑ i, w i
  let t := y.set 12 (.inr u)
  let z := t.set 13 (.inr v)
  have get : GenericRAM.Exec s.width (loadAt 12 12 6 8) y t 2 := by
    simpa only [t,u,i,GenericRAM.Data.set,Function.update_idem] using!
      exec_loadFieldAt (dst := 12) (tmp := 12) hy.ptr found.idx
        ((Nat.add_lt_add_left i.isLt p).trans h.fit) (hy.cdf i)
  have run : GenericRAM.Exec s.width check y z 3 :=
    get.seq (exec_mul (s := t) (a := 11) (b := 7) (x := edge j) (y := ∑ k, w k)
      found.high hy.total)
  have fr := found.frame.trans (Frame.scratch run.within _ (by decide))
  have cmp : more.eval s.width z = some (decide (u < v)) :=
    lt_eval (s := z) (a := 12) (b := 13) s.width rfl rfl
  have iff : edge j ≤ (h.law.bin i).hi ↔ v ≤ u := le_div_iff₀ h.pos
  refine ⟨z,run,?_⟩
  unfold Partition.certify
  split
  · next yes => exact ⟨fr,found.idx,cmp.trans (by simp [(iff.mp yes).not_gt])⟩
  next no => exact ⟨fr,found.low,found.high,cmp.trans (by simp [lt_of_not_ge (mt iff.mpr no)])⟩

/-- The first lookup can use any index, including a bucket table.
Only the slow path needs a linear worst-case bound. -/
def Fast (h : Input s p w x) (fast : CPU 24) (work : Fin d → ℕ) :=
  ∀ a : s.Digit, ∃ y, GenericRAM.ExecWithin s.width fast (x.set 17 (.inl a.val)) y
    (work (h.law.draw a)) ∧ Found h a y

def retryCost (d : ℕ) := 7*d+64

def spec (h : Input s p w x) {fast : CPU 24} {work : Fin d → ℕ}
    (run : Fast h fast work) (cap : ∀ i, work i+3 ≤ retryCost d) :
    (sampler fast).Spec s h.law x (fun i => work i+3) (retryCost d) (Result s x) where
  ready := Ready s x
  enter := fun e => e.enter
  exit := fun e => e.exit
  start a := by
    obtain ⟨y,go,found⟩ := run a
    obtain ⟨z,test,ok⟩ := check_spec h a found
    refine ⟨z,(go.seq test.within).mono ?_,ok⟩
    unfold Partition.certify
    split
    · exact le_rfl
    exact cap _
  refineCell j y e a := by
    obtain ⟨z,go,found⟩ := again_spec h j e.frame e.low e.high a
    obtain ⟨u,test,ok⟩ := check_spec h (extend j a) found
    exact ⟨u,(go.seq test.within).mono (by unfold retryCost; omega),ok⟩

def direct (h : Input s p w x) :
    (sampler first).Spec s h.law x (fun _ => 7*d+18+3) (retryCost d) (Result s x) :=
  spec (work := fun _ => 7*d+18) h (first_spec h) (by intro; unfold retryCost; omega)

end
end RAMLib.Online.Weighted
