import Algorithms.Machine.Memory.Scratch
import Algorithms.Graph.Congestion.EnginePatternWriter

/-! Build the shared empty forest with a single sequential write pass.
Only four scratch registers are needed beyond zero and one. -/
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

def initializeForest (l : LayoutData V E) (b q : ℕ) : Code real 24 :=
  .seq (.op (.const 3 (.rational 0))) <|
  .seq (.op (.const 4 (.word l.scratch))) <|
  .seq (.op (.const 5 (.word q))) (writeEmpty l b)

omit [DecidableEq V] in
theorem init_price : 3+writeCost L B ≤ 4*(L).scratch+29 := by
  have h := intervals (vertices := vertices) (edges := edges)
  unfold writeCost
  omega

theorem initializeForest_spec (G : Network V E) {s : Data real 24}
    (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1)
    (fit : q+(L).scratch < 2^w) :
    ∃ t, ExecWithin w (initializeForest L B q) s t (4*(L).scratch+29) ∧
      EmptyForest G L q w t.mem ∧
      (∀ i : Fin 24, i.val < 3 ∨ 6 < i.val → t.regs i = s.regs i) ∧
      ∀ i, i < q ∨ q+(L).scratch ≤ i → t.mem i = s.mem i := by
  have pos : 1 < 2^w := by
    have h := intervals (vertices := vertices) (edges := edges)
    omega
  let u := ((s.set 3 (.inr 0)).set 4 (.inl (L).scratch)).set 5 (.inl q)
  have init : Constants (L).scratch u := ⟨zero,one,rfl,rfl⟩
  have len := initial_length (vertices := vertices) (edges := edges)
  obtain ⟨t,go,_,_,data,keep⟩ := writeEmpty_spec (b := B) fit pos q u le_rfl
    (by rw [len]) init rfl
  have run : ExecWithin w (initializeForest L B q) s t (4*(L).scratch+29) := by
    unfold initializeForest
    have start := exec_zero (dst := 3) (w := w) (s := s)
    have steps := start.within.seq ((exec_word (dst := 4) (by omega : (L).scratch < 2^w)).within.seq
      ((exec_word (dst := 5) (by omega : q < 2^w)).within.seq go))
    exact steps.mono (by have h := init_price (vertices := vertices) (edges := edges); omega)
  rw [len] at keep
  refine ⟨t,run,initialized G data fit,?_,keep⟩
  intro i hi
  apply RAMLib.Frame.saved run
  fin_cases i <;> first | rfl | simp at hi

/-- One initialization serves every subsequent regional graph and numbering. -/
theorem EmptyForest.reuse (h : EmptyForest G L q w mem)
    (H : Network V E) (v : V ↪ Fin (Fintype.card V)) (e : E ↪ Fin (Fintype.card E)) :
    EmptyForest H (layout B v e) q w mem := by
  refine ⟨h.ptr,?_,h.valid⟩
  intro j lo hi
  rw [h.stored j lo hi,empty_image,empty_image]
  rfl

end GraphAlgorithms.Congestion.Network.Extractor
