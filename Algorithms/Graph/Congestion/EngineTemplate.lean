import Algorithms.Graph.Congestion.EngineInitialize
import Algorithms.Machine.Record.Template

/-! Write the fourteen static fields of the sparse extractor and the
three dynamic end offsets from the record scans. -/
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

def sparseTemplate (l : LayoutData V E) (b : ℕ) : List (Entry (Fin 3)) :=
  .literal 0 :: ((args l b 0).map (fun x => .word (x.elim id (fun _ => 0)) []) ++
    [.word 0 [0],.word 0 [1],.word 0 [2]])

def sparseWriter : Template (Fin 3) 24 := ⟨3,1,5,6,![20,21,4],by decide,by decide⟩

def offsets (G : Network V E) (l : LayoutData V E) (bals targets : V → ℝ) (f : E → ℝ) :
    Fin 3 → ℕ :=
  let j := l.scratch+17+(edgeData G l f).length
  ![j,j+(balanceData l targets).length,l.scratch+17+(recordsIn G l bals targets f).length]

def sparseHeader (G : Network V E) (l : LayoutData V E) (b : ℕ)
    (bals targets : V → ℝ) (f : E → ℝ) :=
  (image G l 0 0 0 0 :: args l b (live (0 : V → ℝ)).card) ++ limits G l bals targets f

theorem sparseTemplate_eq (G : Network V E) (bals targets : V → ℝ) (f : E → ℝ) :
    (sparseTemplate L B).map (Entry.value ℝ (offsets G L bals targets f)) =
      sparseHeader G L B bals targets f := by
  have eq : image G L 0 0 0 0 = .inr 0 := by
    rw [empty_image,emptyCell,ite_eq_left (L).tree.positive]
    rfl
  have nil : live (0 : V → ℝ) = ∅ := by simp [live]
  rw [sparseHeader,eq,nil,Finset.card_empty]
  simp only [sparseTemplate,args,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    Entry.value,Rat.cast_zero,List.sum_nil,Nat.add_zero,List.sum_cons,Nat.zero_add]
  rfl

theorem sparseHeader_valid (G : Network V E) (bals targets : V → ℝ) (f : E → ℝ)
    (wide : 2^W ≤ 2^w) (fit : (L).scratch+17+(recordsIn G L bals targets f).length < 2^w) :
    Valid w (sparseHeader G L B bals targets f) := by
  apply Valid.append ((header_valid G 0 0 0 (space vertices edges) rfl).widen wide)
  simp only [recordsIn,List.length_append] at fit
  simp [Valid,admissible,limits,recordsIn]
  omega

end GraphAlgorithms.Congestion.Network.Extractor
