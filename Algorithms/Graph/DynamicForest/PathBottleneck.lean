import Algorithms.Graph.DynamicForest.PathReduction

/-! An interface in terms of edge weights. A path ties at the minimum exactly when all those minimizing edges are cut upon saturation. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest.Machine
open Classical RAMLib.Sequence RAMLib.Algebraic.PathNode RAMLib.Algebraic.PathLookup
open RAMLib.Algebraic.Spine RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} {a : Layout V} {s t : RAMLib.Algebraic.Spine.State} {P D : V → V → Prop}
    {w b p n : ℕ} {f : V → ℝ} {v x : V} {A : Shelf V} {r : Rope V} {up : V → Option V}
variable {idx : Index V} {z z' : Bank} {k : ℝ} {e : Exposure V}
open RAMLib.Algebraic (belowLength wordLt_eval)
variable {base o : ℕ} {xs : List V} {u y : V}
variable {stop : ℕ} {c : Cleaned V} {m : Bank}

open GraphAlgorithms.Congestion.Network

def cutCost (b n d : ℕ) :=
  subtractCost b (1+2*d) (n + (2+3*d)*(1+3*b)) + 28

variable [Fintype V]

/-- The list contains all and only exhausted children. No assumptions on
the order of equal minima are required. -/
theorem bottleneck_program (root : Rooted P) (rep : Represents P up)
    (positive : ∀ ⦃x y⦄, P x y → 0 < f x)
    (labels : V ↪ Fin (Fintype.card V)) (size : Fintype.card V < 2^b) (x : V) (k : ℝ) :
    let a := arena b labels
    ∃ m, ∃ xs : List V, ∃ j, Bottleneck P x f m ∧ xs.Nodup ∧
      (∀ v, v ∈ xs ↔ OnPath P x v ∧ f v = capBy k m) ∧
      ExecutesSlice (reduceWidth b) (reducePath.program 43) (cutEntry a b f up x k)
        (.inr (capBy k m) :: xs.map (leaf a)) j ∧ j ≤ cutCost b (Fintype.card V) xs.length := by
  let idx : Index V := ⟨up,(Index.init f).paths⟩
  let e := idx.view b (Fintype.card V) x
  let m := (DynamicForest.drain e k).before
  let g := shifted P x f (-capBy k m)
  let c := clean b (Fintype.card V) (1+2*Fintype.card V) (idx.drained e k) [x]
  have ok : idx.Valid P (fun _ _ => False) f := ⟨rep,(Index.initial _).paths,⟨by simp,by simp⟩⟩
  obtain ⟨valid,best,_,fee⟩ := ok.drain root size x k
  obtain ⟨pos,cover⟩ := best.residual positive k
  have ans : Cleared P (access P (fun _ _ => False) x) g b [x] c :=
    clean_path size root valid pos cover
  obtain ⟨j,run,bd⟩ := reducePath_spec root rep positive labels size x k
  refine ⟨m,c.removed,j,best,ans.unique,?_,run,bd.trans ?_⟩
  · intro v
    rw [ans.exactCuts]
    constructor
    · rintro ⟨zero,y,edge⟩
      unfold g shifted at zero
      split at zero
      next hit => exact ⟨hit,sub_eq_zero.mp zero⟩
      exact ((positive edge).ne' zero).elim
    rintro ⟨hit,val⟩
    refine ⟨by simp [g,shifted,hit,val],?_⟩
    by_contra! none
    exact hit.2 none
  obtain ⟨L,_,pay⟩ := ans.state
  have init : potential P (fun _ _ => False) ≤ Fintype.card V := Finset.card_le_univ _
  have checks : c.queries = 1+2*c.removed.length := ans.queries
  change e.splices + _ ≤ _ at fee
  have work : e.splices+c.splices ≤ Fintype.card V + (2+3*c.removed.length)*(1+3*b) := by
    rw [checks,Nat.add_assoc,show 2*c.removed.length+c.removed.length =
      3*c.removed.length by omega,Nat.add_mul,one_mul] at pay
    rw [Nat.add_mul,Nat.mul_comm 2 (1+3*b)]
    omega
  change subtractCost b c.queries (e.splices+c.splices)+28 ≤ _
  rw [checks]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ work) _) _

end GraphAlgorithms.DynamicForest.Machine
