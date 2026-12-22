import Algorithms.Machine.RAM.Realization
import Algorithms.Graph.Congestion.EngineTemplate

/-! Convert physical end pointers to virtual offsets and fill the
reserved header after writing the sparse records. -/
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

open RAMLib RAMLib.Algebraic.Record
variable {s : Data real 24}

def adjust (p k : ℕ) : Code real 24 :=
  .seq (.op (.const 3 (.word (p+k)))) <| .seq (.op (.const 5 (.word p))) <|
  .seq (.op (.alu .wordSub 20 ![20,5])) <| .seq (.op (.alu .wordSub 21 ![21,5]))
  (.op (.alu .wordSub 4 ![4,5]))

def sealInput (p : ℕ) (l : LayoutData V E) (b : ℕ) : Code real 24 :=
  .seq (adjust p l.scratch) (sparseWriter.write (sparseTemplate l b))

local notation "ends" => offsets G L bals targets f
local notation "items" => recordsIn G L bals targets f

theorem sealInput_spec (one : s.regs 1 = .inl 1)
    (edge : s.regs 20 = .inl (p+ends 0))
    (tgt : s.regs 21 = .inl (p+ends 1)) (src : s.regs 4 = .inl (p+ends 2))
    (buf : OutputsSlice s.mem (p+(L).scratch+17) items)
    (room : p+2^W < 2^w) :
    ∃ t, ExecWithin w (sealInput p L B) s t 73 ∧
      OutputsSlice t.mem (p+(L).scratch) (payload G L B bals targets f) ∧
      (∀ i, i ∉ ([3,4,5,6,20,21] : List (Fin 24)) → t.regs i = s.regs i) ∧
      ∀ i, i < p+(L).scratch ∨ p+(L).scratch+17 ≤ i → t.mem i = s.mem i := by
  have sp := space vertices edges
  have cap := sp.work
  have hi := sp.cuts
  have start := Extractor.room vertices edges
  have size := record_count G L bals targets f
  have fit : p+(L).scratch+17+(items).length < 2^w := by dsimp only at start; omega
  have bound (i : Fin 3) : p+ends i < 2^w := by
    fin_cases i <;> simp [offsets,recordsIn] at fit ⊢ <;> omega
  let u := (((((s.set 3 (.inl (p+(L).scratch))).set 5 (.inl p)).set 20
    (.inl (p+ends 0-p))).set 21 (.inl (p+ends 1-p))).set 4 (.inl (p+ends 2-p)))
  have go : Exec w (adjust p (L).scratch) s u 5 := by
    unfold adjust
    exact thenDo 4 (exec_word (by omega : p+(L).scratch < 2^w)) <|
      thenDo 3 (exec_word (by omega : p < 2^w)) <|
      thenDo 2 (exec_wordSub (i := p+ends 0) (j := p) edge rfl (bound 0) (by omega)) <|
      thenDo 1 (exec_wordSub (i := p+ends 1) (j := p) tgt rfl (bound 1) (by omega))
        (exec_wordSub (i := p+ends 2) (j := p) src rfl (bound 2) (by omega))
  have input (i) : u.regs (sparseWriter.src i) = .inl (ends i) := by
    fin_cases i <;> exact congrArg Sum.inl (Nat.add_sub_cancel_left _ _)
  have valid := sparseHeader_valid G bals targets f (vertices := vertices) (edges := edges)
    (by omega : 2^W ≤ 2^w) (by omega)
  rw [← sparseTemplate_eq] at valid
  have price : ∀ e ∈ sparseTemplate L B, e.cost+2 ≤ 4 := by
    simp [sparseTemplate,args,Entry.cost]
  have len : (sparseTemplate L B).length = 17 := rfl
  obtain ⟨t,run,regs,_,data,keep⟩ := Template.write_spec (sparseTemplate L B)
    (u := sparseWriter) (s := u) (p := p+(L).scratch) rfl one input
    (fun i => by have := bound i; omega) valid price (by rw [len]; omega)
  rw [sparseTemplate_eq] at data
  rw [len] at keep run
  have tail := keepSlice buf (other := t.mem) (fun i lo _ => keep i (.inr lo))
  have out := joinSlices data tail
  rw [sparseHeader,List.append_assoc,List.cons_append] at out
  refine ⟨t,go.within.seq run,out,?_,keep⟩
  intro i h
  simp at h
  rw [regs i (by simp [sparseWriter,h])]
  simp [u,Data.set,h]

end GraphAlgorithms.Congestion.Network.Extractor
