module
public import Algorithms.Structures.Sequence.PathTail

/-! An explicit input encoding for singleton paths, arbitrary weights and optional outgoing links. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine PathCut
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}
variable {v : α} {d : ℝ} {ls rs : List (α × ℝ)}

def leafData (a : Layout α) (weight : α → ℝ) (j : ℕ) : ℕ ⊕ ℝ :=
  if j%6 = 0 then .inr (Function.extend (fun x => (a.label x).val) weight (fun _ => 0) (j/6))
  else if j%6 = 1 then .inr 0 else if j%6 = 2 then .inl 1 else .inl 0

def memory (a : Layout α) (p : ℕ) (weight : α → ℝ) (next : α → Option α)
    (j : ℕ) : ℕ ⊕ ℝ :=
  if j < a.start then leafData a weight j
  else if p ≤ j then .inl (Function.extend (fun x => p + a.addr 0 x)
    (fun x => ref a (next x)) (fun _ => 0) j)
  else .inl 0

def input (a : Layout α) (b : ℕ) (weight : α → ℝ) (next : α → Option α) (v : Option α) :
    Spine.State :=
  ⟨fun i => .inl (match i.val with
    | 1 => 1
    | 2 => 2*a.size
    | 12 | 22 => a.buffer b
    | 18 => ref a v
    | 20 => a.start
    | 24 => limit a b
    | _ => 0),
    memory a (limit a b) weight next⟩

variable (weight : α → ℝ) (next : α → Option α) (v : Option α)

theorem input_links (a : Layout α) (b : ℕ) :
    Links a (limit a b) next (input a b weight next v) := by
  intro x
  have inj : Function.Injective (fun x => limit a b + a.addr 0 x) :=
    fun _ _ e => (a.unique (Nat.add_left_cancel e)).2
  have le : a.start ≤ limit a b := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  simp only [input,memory,ite_eq_right (by omega : ¬limit a b + a.addr 0 x < a.start),
    ite_eq_left (Nat.le_add_right ..)]
  exact congrArg Sum.inl (inj.extend_apply _ _ x)

theorem input_ready (ok : Arena w b a) :
    Ready w b a (fun _ _ => none) (input a b weight next v) := by
  have zero (j : ℕ) (lo : a.start ≤ j) (hi : j < a.buffer b) :
      (input a b weight next v).mem j = .inl 0 := by
    have le : a.buffer b ≤ limit a b := Nat.le_add_right _ _
    simp [input,memory,not_lt.mpr lo,show ¬limit a b ≤ j by omega]
  have bound (n) (hn : n < b) (x : α) : a.addr n x + 1 < a.buffer b := by
    have := Nat.mul_le_mul_right a.size hn
    rw [Nat.succ_mul] at this
    have := (a.label x).isLt
    unfold Layout.addr Layout.buffer
    omega
  refine ⟨⟨ok.toSpace,⟨rfl,rfl,rfl,rfl⟩,rfl,
    ⟨a.range (room_of_space ok.toSpace),?_,?_⟩⟩,ok,rfl⟩
  · exact fun n hn x => zero _ (Nat.le_add_right _ _) (Nat.lt_of_succ_lt (bound n hn x))
  exact fun n hn x => zero _ (Nat.le_succ_of_le (Nat.le_add_right _ _)) (bound n hn x)

theorem input_leaf (ok : Arena w b a) (pos : 0 < b) (x : α) :
    Resident a (fun _ _ => none) (input a b weight next v) (Rope.pack (Tree.leaf (x,weight x))) := by
  have inj : Function.Injective (fun x => (a.label x).val) :=
    fun _ _ e => a.label.injective (Fin.ext e)
  have bound := ok.bound 0 pos x
  rw [slot_eq,Nat.zero_mul,Nat.zero_add] at bound
  refine ⟨⟨⟨⟨0,trivial,?_⟩,trivial⟩,trivial⟩,trivial,rfl⟩
  change Record.Packed (view (input a b weight next v)) (slot a 0 x)
    [.inr (weight x),.inr 0,.inl 1,.inl 0,.inl 0,.inl 0]
  rw [slot_eq,Nat.zero_mul,Nat.zero_add]
  have cell (k : ℕ) (lt : k < 6) :
      (view (input a b weight next v)).mem (6*(a.label x).val+k) =
      leafData a weight (6*(a.label x).val+k) := ite_eq_left (by omega)
  have value := inj.extend_apply weight (fun _ => 0) x
  simp only [Record.Packed]
  refine ⟨(cell 0 (by decide)).trans ?_,(cell 1 (by decide)).trans ?_,
    (cell 2 (by decide)).trans ?_,(cell 3 (by decide)).trans ?_,
    (cell 4 (by decide)).trans ?_,(cell 5 (by decide)).trans ?_,trivial⟩
  all_goals simp [leafData,value]

end RAMLib.Algebraic.PathStore
