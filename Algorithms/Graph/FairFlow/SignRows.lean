import Algorithms.Graph.FairFlow.Bits
import Algorithms.Graph.Congestion.RegionDraw

/-! Index the fair bit buffer by level and remaining depth. The physical
layout of each draw is a concatenation of one word row per round. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Registers Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] {G : Network V E}
    {b q w n m a p H endAt : ℕ} {s t : D}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
local notation "K" => confidence b b

def drawBase (q b n i j : ℕ) :=
  q + (i*depth b+j)*(gameRounds b (confidence b b)*n)

def Signs (s : D) (q : ℕ) (draw : Draw V b (confidence b b)) :=
  ∀ (r : Fin (gameRounds b (confidence b b))) (v : V), s.mem (q+r.val*Fintype.card V+(Fintype.equivFin V v).val) = .inl (draw r v).toNat

def Table (s : D) (q : ℕ) (tape : Tape V b (confidence b b)) :=
  ∀ (i : Fin b) j r v, s.mem (q+(signAddr (Fintype.equivFin V) i j r v).val) =
    .inl (tape i j r v).toNat

theorem drawBase_le (q n : ℕ) (i : Fin b) (j : Fin (depth b)) :
    drawBase q b n i.val j.val + gameRounds b K*n ≤ q + signCount b n := by
  have lt : i.val*depth b+j.val < b*depth b := by
    have h := Nat.mul_le_mul_right (depth b) i.isLt
    rw [Nat.succ_mul] at h
    omega
  unfold drawBase signCount
  rw [Nat.add_assoc,← Nat.succ_mul,← Nat.mul_assoc b]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _

variable {tape : Tape V b (confidence b b)}

theorem Table.row (h : Table s q tape) (i : Fin b) (j : Fin (depth b)) :
    (∀ x, q ≤ x → x < q+signCount b N → t.mem x = s.mem x) →
      Signs (b := b) t (drawBase q b N i.val j.val) (tape i j) := by
  intro keep r v
  have pos := (signAddr enumV i j r v).isLt
  have eq : drawBase q b N i.val j.val + r.val*N + (enumV v).val =
      q + (signAddr enumV i j r v).val := by
    simp only [drawBase,signAddr,finProdFinEquiv_apply_val]
    ring
  rw [eq,keep _ (by omega) (by omega)]
  exact h i j r v

end GraphAlgorithms.Congestion.Network.Traversal
