import Algorithms.Graph.Congestion.EngineExtent
import Algorithms.Machine.Algebraic.Exchange.Invoke

/-! Keep the empty forest at a fixed address across calls. The caller
supplies a local header and sparse records after the virtual prefix. -/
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

structure EmptyForest (G : Network V E) (l : LayoutData V E) (q w : ℕ)
    (mem : ℕ → ℕ ⊕ ℝ) : Prop where
  ptr : mem q = .inl l.scratch
  stored : ∀ j, 0 < j → j < l.scratch → mem (q+j) = image G l 0 0 0 j
  valid : ∀ i, i < l.scratch → admissible w (mem (q+i)) = true

theorem EmptyForest.keep {other : ℕ → ℕ ⊕ ℝ} (h : EmptyForest G l q w mem)
    (same : ∀ i, q ≤ i → i < q+l.scratch → other i = mem i) (pos : 0 < l.scratch) :
    EmptyForest G l q w other := by
  refine ⟨(same q le_rfl (by omega)).trans h.ptr,
    fun i lo hi => (same _ (by omega) (by omega)).trans (h.stored i lo hi),?_⟩
  intro i hi
  rw [same _ (by omega) (by omega)]
  exact h.valid _ hi

def payload (G : Network V E) (l : LayoutData V E) (b : ℕ)
    (bals targets : V → ℝ) (f : E → ℝ) :=
  image G l 0 0 0 0 :: (args l b (live (0 : V → ℝ)).card ++
    (limits G l bals targets f ++ recordsIn G l bals targets f))

theorem EmptyForest.input (h : EmptyForest G L q w mem)
    (zero : mem p = .inl 0)
    (data : OutputsSlice mem (p+65+(L).scratch) (payload G L B bals targets f))
    (sep : p+65+2^W ≤ q) :
    SparseInput G L B bals targets f
      (Spill.state 65 p (Exchange.memory (p+65) q (L).scratch mem)) := by
  have size := space vertices edges
  have fit := room vertices edges
  have h₁ := size.work
  have h₂ := size.cuts
  have pos := size.start
  have small : (L).scratch < 2^W := by omega
  have low : p+65+(L).scratch ≤ q := by omega
  refine ⟨?_,?_,?_,?_⟩
  · change mem (Exchange.atIndex (p+65) q (L).scratch (p+0)) = _
    rw [Exchange.before low (by omega),Nat.add_zero,zero]
  · change mem (Exchange.atIndex (p+65) q (L).scratch (p+65+0)) = _
    rw [Exchange.inside low (by omega),Nat.add_zero,h.ptr]
  · intro j lo hi
    change mem (Exchange.atIndex (p+65) q (L).scratch (p+65+j)) = _
    rw [Exchange.inside low hi,h.stored j lo hi]
  intro i hi
  have len := record_count G L bals targets f
  have valid := hi
  simp only [List.length_cons,List.length_append,args,limits,List.length_nil] at hi
  change mem (Exchange.atIndex (p+65) q (L).scratch (p+65+((L).scratch+i))) = _
  rw [Exchange.gap (by omega) (by omega),← Nat.add_assoc]
  exact data i valid

end GraphAlgorithms.Congestion.Network.Extractor
