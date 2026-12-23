module
import Algorithms.Structures.Sequence.PathQuery

/-! Install a two-leaf tree and immediately locate its second leaf.
Addresses one through eight hold the parent table. The log starts at
nine and the query at eighteen. -/
noncomputable section
namespace RAMLib.Algebraic.PathLookup.Tests
open RAMLib.Sequence Cslib.GenericRAM

private def a : Layout (Fin 2) := ⟨1,by decide,2,Function.Embedding.refl _⟩
private def l := Tree.leaf ((0 : Fin 2),(0 : ℝ))
private def r := Tree.leaf ((1 : Fin 2),(0 : ℝ))
private def tree := Tree.two l r
private def root := a.addr 1 tree.key
private def us := Guide.pair l r ++ (Rope.pack tree).mark
private def g : Guide (Fin 2) := fun _ _ => none
private def start : State :=
  ⟨![.inl 0,.inl 1,.inl 0,.inl 9,.inl 0,.inl 0,.inl 18],
    fun j => .inl (match j with
    | 9 | 14 => 1
    | 10 | 13 | 15 => root
    | 12 | 18 => 3
    | _ => 0)⟩

private theorem init : Prepared 14 2 a g us start := by
  have room : a.room 14 2 := by unfold Layout.room; decide +kernel
  refine ⟨space (by decide) (by decide +kernel) (by decide +kernel),
    ⟨a.range room,?_,?_⟩,⟨rfl,rfl,rfl,rfl⟩,
    ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,trivial⟩⟩
  all_goals
    intro n hn x
    have nh : n = 0 ∨ n = 1 := by omega
    have xh : x = 0 ∨ x = 1 := by omega
    rcases nh with rfl|rfl <;> rcases xh with rfl|rfl <;> rfl

example : ∃ t, Exec (M := Algebraic.real) 14 applyQuery start t 56 ∧ t.regs 3 = .inl 1 ∧
    t.regs 4 = .inl root ∧ t.mem 18 = .inl 3 := by
  have build : Rope.Installs g (Rope.pack tree) (Guide.pair l r) :=
    Guide.build_two (Guide.Inner.keep (t := l) trivial) (Guide.Inner.keep (t := r) trivial)
  have short : us.length ≤ capacity 2 := by change 3 ≤ capacity 2; decide +kernel
  obtain ⟨t,e,ok⟩ := install build.close
    (by change ([0,1] : List (Fin 2)).Nodup; decide)
    (by change 2 < 2^2; decide) short init
  obtain ⟨u,run,atEnd,key,_,fr⟩ := query (r := tree) (x := 1) (i := 1) init e short rfl ok
    (by change 2 < 2^2; decide) rfl
  exact ⟨u,run,atEnd.rank,key,fr 18 (.inr (by decide +kernel))⟩

end RAMLib.Algebraic.PathLookup.Tests
