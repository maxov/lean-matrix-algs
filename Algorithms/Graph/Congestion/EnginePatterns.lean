import Algorithms.Graph.Congestion.EngineEmptyImage
import Algorithms.Machine.Record.RepeatWriter

/-! Encode the initial memory as runs of fixed register patterns.
Cell zero is the header pointer, so the first run starts at offset one. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : Network V E}
    {l : LayoutData V E} {b w p q n : ℕ} {f : E → ℝ} {bals targets : V → ℝ}
    {vertices : V ↪ Fin (Fintype.card V)} {edges : E ↪ Fin (Fintype.card E)}
    {mem : ℕ → ℕ ⊕ ℝ}
local notation "B" => pathWidth V
local notation "W" => width V E
local notation "L" => layout (pathWidth V) vertices edges

open RAMLib.Algebraic.Record
local notation "N" => Fintype.card V
local notation "M" => Fintype.card E

def leafPattern : List (ℕ ⊕ ℝ) := [.inr 0,.inl 1,.inl 0,.inl 0,.inl 0,.inr 0]
def edgePattern : List (ℕ ⊕ ℝ) := [.inl 0,.inl 0,.inr 0]

def initialCells (l : LayoutData V E) (b : ℕ) : List (ℕ ⊕ ℝ) :=
  .inl l.scratch ::
    (copies (b*N) leafPattern ++
     copies (l.start-l.tree.start) [.inl 0] ++
     copies (l.buckets-l.start) [.inr 0] ++
     copies (l.nodes-l.buckets) [.inl 0] ++
     copies M edgePattern ++
     copies N [.inl 0])

variable {i j : ℕ}

theorem leaf_at (data : OutputsSlice mem (q+1) (copies n leafPattern))
    (pos : 0 < i) (bound : i < 6*n+1) : mem (q+i) = leafCell i := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have fit : i < (copies n leafPattern).length := by
    rw [copies_length,show leafPattern.length = 6 from rfl]; omega
  rw [show q+i.succ = q+1+i by omega,data i fit,copies_get fit (by decide)]
  change leafPattern[i%6]'_ = _
  unfold leafCell
  have : i%6 = 0 ∨ i%6 = 1 ∨ i%6 = 2 ∨ i%6 = 3 ∨ i%6 = 4 ∨ i%6 = 5 := by omega
  rcases this with h|h|h|h|h|h <;> simp only [h] <;> split_ifs <;> first | rfl | omega

theorem edge_at (data : OutputsSlice mem (q+p) (copies n edgePattern))
    (lo : p ≤ i) (hi : i < p+3*n) :
    mem (q+i) = if (i-p)%3 = 2 then .inr 0 else .inl 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
  have fit : i < (copies n edgePattern).length := by
    rw [copies_length,show edgePattern.length = 3 from rfl]; omega
  rw [← Nat.add_assoc,data i fit,copies_get fit (by decide),Nat.add_sub_cancel_left]
  change edgePattern[i%3]'_ = _
  have : i%3 = 0 ∨ i%3 = 1 ∨ i%3 = 2 := by omega
  rcases this with h|h|h <;> simp only [h] <;> rfl

theorem constant_at {x : ℕ ⊕ ℝ} (data : OutputsSlice mem (q+p) (copies n [x]))
    (lo : p ≤ i) (hi : i < p+n) : mem (q+i) = x := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
  have fit : i < (copies n [x]).length := by simp; omega
  rw [← Nat.add_assoc,data i fit,copies_get fit (by simp)]
  simp

end GraphAlgorithms.Congestion.Network.Extractor
