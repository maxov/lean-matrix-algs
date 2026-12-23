module
public import Algorithms.Structures.Sequence.FetchNode

/-! Point to the children of a new balanced branch. The program
reads their cached records, builds the branch, writes its record and
publishes the index. No encoded edits are required as inputs. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathNode
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup
variable {α : Type} {h b w p : ℕ} {a : Layout α} {s t : Machine}
    {x y z : Tree α h}

variable {g : Guide α}

def firstTwo : Code real 24 := .seq (fetch 3 6 9) (fetch 4 7 10)
def binary : Code real 24 := .seq firstTwo buildTwo
def ternary : Code real 24 := .seq firstTwo (.seq (fetch 5 8 11) buildThree)

structure PairReady (w b : ℕ) (a : Layout α) (g : Guide α)
    (s t : Machine) (x y : Tree α h) : Prop where
  start : Start w b a g t
  base : t.regs 20 = .inl a.start
  left : Child a t x 3 6 9
  right : Child a t y 4 7 10
  third : t.regs 5 = s.regs 5
  mem : t.mem = s.mem

theorem firstTwo_spec (init : Start w b a g s) (ar : Arena w b a) (base : s.regs 20 = .inl a.start)
    (l : s.regs 3 = .inl (a.addr h x.key)) (r : s.regs 4 = .inl (a.addr h y.key))
    (hl : Lives a s x) (hr : Lives a s y)
    (len : x.items.length + y.items.length < 2^b) :
    ∃ t, Exec w firstTwo s t 18 ∧ PairReady w b a g s t x y := by
  obtain ⟨d,run,one⟩ := fetch_spec (j := 6) (k := 9) ar base init.setup.one hl
    (by omega) l (by decide)
  have keep (i : Fin 24) (hi : i.val ≤ 5 ∨ i = 12 ∨ i = 20 ∨ i = 22) : d.regs i = s.regs i :=
    one.regs i (by omega) (by omega) (by omega)
  obtain ⟨u,e,two⟩ := fetch_spec (j := 7) (k := 10) ar
    ((keep 20 (by decide)).trans base) ((keep 1 (by decide)).trans init.setup.one)
    (hr.frame (fun _ _ _ _ i _ _ => congrFun one.mem i))
    (by omega) ((keep 4 (by decide)).trans r) (by decide)
  have fixed (i : Fin 24) (hi : i.val ≤ 5 ∨ i = 12 ∨ i = 20 ∨ i = 22) : u.regs i = s.regs i :=
    (two.regs i (by omega) (by omega) (by omega)).trans (keep i hi)
  have mem := two.mem.trans one.mem
  refine ⟨u,run.seq e,⟨init.frame mem (fun n hn => fixed n (by omega)),
    (fixed 20 (by decide)).trans base,one.child.frame ?_ ?_ ?_,two.child,fixed 5 (by decide),mem⟩⟩
  all_goals exact two.regs _ (by decide) (by decide) (by decide)

variable [DecidableEq α]

theorem binary_spec (init : Start w b a g s) (ar : Arena w b a) (base : s.regs 20 = .inl a.start)
    (l : s.regs 3 = .inl (a.addr h x.key)) (r : s.regs 4 = .inl (a.addr h y.key))
    (hl : Present a g s x) (hr : Present a g s y) (nd : (Tree.two x y).keys.Nodup)
    (len : (Tree.two x y).items.length < 2^b) :
    ∃ v, Exec w binary s v 98 ∧ Committed w b a g s v (Tree.two x y) (Guide.pair x y) := by
  obtain ⟨t,read,both⟩ := firstTwo_spec init ar base l r hl.lives hr.lives
    (by rwa [Tree.two_items,List.length_append] at len)
  obtain ⟨u,e,ok⟩ := buildTwo_spec both.start ar both.base both.left both.right
    (hl.frame both.mem) (hr.frame both.mem) nd len
  exact ⟨u,read.seq e,ok.frame_input both.mem⟩

theorem ternary_spec (init : Start w b a g s) (ar : Arena w b a) (base : s.regs 20 = .inl a.start)
    (l : s.regs 3 = .inl (a.addr h x.key)) (m : s.regs 4 = .inl (a.addr h y.key))
    (r : s.regs 5 = .inl (a.addr h z.key)) (hl : Present a g s x) (hm : Present a g s y)
    (hr : Present a g s z) (nd : (Tree.three x y z).keys.Nodup)
    (len : (Tree.three x y z).items.length < 2^b) :
    ∃ v, Exec w ternary s v 130 ∧
      Committed w b a g s v (Tree.three x y z) (Guide.triple x y z) := by
  have size := len
  rw [Tree.three_items,List.length_append,List.length_append] at size
  obtain ⟨t,read,both⟩ := firstTwo_spec init ar base l m hl.lives hm.lives (by omega)
  obtain ⟨u,e,third⟩ := fetch_spec (j := 8) (k := 11) ar both.base both.start.setup.one
    (hr.frame both.mem).lives (by omega) (both.third.trans r) (by decide)
  have mem := third.mem.trans both.mem
  have start := both.start.frame third.mem (fun i hi =>
    third.regs i (by omega) (by omega) (by omega))
  obtain ⟨v,run,ok⟩ := buildThree_spec start ar
    ((third.regs 20 (by decide) (by decide) (by decide)).trans both.base)
    (both.left.frame (by exact third.regs _ (by decide) (by decide) (by decide))
      (by exact third.regs _ (by decide) (by decide) (by decide))
      (by exact third.regs _ (by decide) (by decide) (by decide)))
    (both.right.frame (by exact third.regs _ (by decide) (by decide) (by decide))
      (by exact third.regs _ (by decide) (by decide) (by decide))
      (by exact third.regs _ (by decide) (by decide) (by decide)))
    third.child (hl.frame mem) (hm.frame mem) (hr.frame mem) nd len
  exact ⟨v,read.seq (e.seq run),ok.frame_input mem⟩

end RAMLib.Algebraic.PathNode
