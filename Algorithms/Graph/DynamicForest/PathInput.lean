import Algorithms.Structures.Sequence.PathInput
import Algorithms.Graph.DynamicForest.PathProgram

/-! A forest can start with singleton preferred paths. Its parent array need not be empty. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest.Machine
open Classical RAMLib.Sequence RAMLib.Algebraic.PathNode RAMLib.Algebraic.PathLookup
open RAMLib.Algebraic.Spine RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} {a : Layout V} {s t : RAMLib.Algebraic.Spine.State} {P D : V → V → Prop}
    {w b p n : ℕ} {f : V → ℝ} {v x : V} {A : Shelf V} {r : Rope V} {up : V → Option V}

theorem initial_store (labels : V ↪ Fin n) (size : n < 2^b) (wide : 2*b+10 ≤ w)
    (weight : V → ℝ) (parent : V → Option V) (x : Option V) :
    let a := arena b labels
    Stored w b a (limit a b) parent (Index.init weight).paths (input a b weight parent x) := by
  let a := arena b labels
  have ar : Arena w b a := arena_fit _ size.le wide
  refine ⟨⟨⟨_,input_ready weight parent x ar,?_⟩,rfl,le_rfl,stack_room _ size.le wide⟩,
    links_fit _ size.le wide,input_links weight parent x a b⟩
  intro v
  have pos : 0 < b := by
    have ix := (labels v).isLt
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at size
    omega
  let l := Rope.pack (Tree.leaf (v,weight v))
  have hold : (Index.init weight).paths.Holds l := by
    refine ⟨⟨trivial,rfl⟩,?_⟩
    intro h y eq
    change some (0,v) = some (h,y) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    rfl
  exact ⟨l,by simp [l,Rope.keys],hold,show 1 < 2^b from one_lt_pow₀ (by decide) pos.ne',
    input_leaf weight parent x ar pos v⟩

variable [Fintype V]

theorem root_from_input (h : Rooted P) (rep : Represents P up)
    (labels : V ↪ Fin (Fintype.card V)) (size : Fintype.card V < 2^b)
    (width : 2*b+10 ≤ w) (pc : 14 ≤ w) (weight : V → ℝ) (x : V) :
    let a := arena b labels
    let s := input a b weight up (some x)
    let prog := accessPath.program 16
    (∃ y j, Executes w prog ⟨0,s⟩ (.inl (a.addr 0 y)) j ∧
      j ≤ cost b (1+Fintype.card V)+1 ∧ Above P x y ∧ IsRoot P y) ∧
    ∀ fuel, RAMLib.Clock.Space w prog fuel ⟨0,s⟩ (workspace b (limit a b)) := by
  let idx : Index V := {Index.init weight with up := up}
  have ok : idx.Valid P (fun _ _ => False) weight :=
    ⟨rep,(Index.initial _).paths,⟨by simp,by simp⟩⟩
  obtain ⟨⟨_,y,j,le,_,halt,above,root,_⟩,space⟩ :=
    root_program (x := x) h ok size pc (initial_store labels size width weight up (some x)) rfl
  have bound : changes (fun _ _ => False) (access P (fun _ _ => False) x) ≤
      Fintype.card V := Finset.card_le_univ _
  exact ⟨⟨y,j+1,halt,Nat.succ_le_succ (le.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left bound _)) _)),above,root⟩,space⟩

end GraphAlgorithms.DynamicForest.Machine
