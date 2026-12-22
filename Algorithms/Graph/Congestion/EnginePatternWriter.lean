import Algorithms.Graph.Congestion.EnginePatternLayout

/-! Six repeated records suffice for every forest size. The code uses
the same number of instructions in its program text for all dimensions. -/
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

structure Constants (size : ℕ) (s : Data real 24) : Prop where
  zero : s.regs 0 = .inl 0
  one : s.regs 1 = .inl 1
  field : s.regs 3 = .inr 0
  ptr : s.regs 4 = .inl size

def writeEmpty (l : LayoutData V E) (b : ℕ) : Code real 24 :=
  .seq (RAMLib.Algebraic.Record.emit 5 1 [4]) <|
  .seq (pattern 5 1 6 [3,1,0,0,0,3] (b*N)) <|
  .seq (pattern 5 1 6 [0] (l.start-l.tree.start)) <|
  .seq (pattern 5 1 6 [3] (l.buckets-l.start)) <|
  .seq (pattern 5 1 6 [0] (l.nodes-l.buckets)) <|
  .seq (pattern 5 1 6 [0,0,3] M) (pattern 5 1 6 [0] N)

def writeCost (l : LayoutData V E) (b : ℕ) :=
  2+(b*N*14+4+((l.start-l.tree.start)*4+4+((l.buckets-l.start)*4+4+
    ((l.nodes-l.buckets)*4+4+(M*8+4+(N*4+4))))))

omit [DecidableEq V] in
theorem writeEmpty_spec (wide : q+l.scratch < 2^w) (pos : 1 < 2^w) :
    Writer w 5 q (q+l.scratch) (Constants l.scratch) (writeEmpty l b)
      (initialCells l b) (writeCost l b) := by
  have stable (s t : Data real 24) (h : Constants l.scratch s)
      (keep : ∀ i, i ≠ 5 → i ≠ 6 → t.regs i = s.regs i)
      (_ : ∀ j, j < q ∨ q+l.scratch ≤ j → t.mem j = s.mem j) : Constants l.scratch t :=
    ⟨(keep 0 (by decide) (by decide)).trans h.zero,(keep 1 (by decide) (by decide)).trans h.one,
      (keep 3 (by decide) (by decide)).trans h.field,(keep 4 (by decide) (by decide)).trans h.ptr⟩
  have first : Writer w 5 q (q+l.scratch) (Constants l.scratch)
      (RAMLib.Algebraic.Record.emit 5 1 [4]) [.inl l.scratch] 2 :=
    Writer.emit wide (by decide) (by decide) (fun _ h => ⟨h.one,by simp [h.ptr]⟩)
      (by simp [Valid,admissible]; omega) (fun s t h k => stable s t h (fun i ne _ => k i ne))
  have leaf : Writer w 5 q (q+l.scratch) (Constants l.scratch)
      (pattern 5 1 6 [3,1,0,0,0,3] (b*N)) (copies (b*N) leafPattern) (b*N*14+4) :=
    Writer.pattern _ wide (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun _ h => ⟨h.one,by simp [leafPattern,h.one,h.field,h.zero]⟩)
      (by simp [Valid,leafPattern,admissible,pos]) stable
  have word (n : ℕ) : Writer w 5 q (q+l.scratch) (Constants l.scratch)
      (pattern 5 1 6 [0] n) (copies n [.inl 0]) (n*4+4) :=
    Writer.pattern _ wide (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun _ h => ⟨h.one,by simp [h.zero]⟩) (by simp [Valid,admissible]) stable
  have field (n : ℕ) : Writer w 5 q (q+l.scratch) (Constants l.scratch)
      (pattern 5 1 6 [3] n) (copies n [.inr 0]) (n*4+4) :=
    Writer.pattern _ wide (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun _ h => ⟨h.one,by simp [h.field]⟩) (by simp [Valid,admissible]) stable
  have edge : Writer w 5 q (q+l.scratch) (Constants l.scratch)
      (pattern 5 1 6 [0,0,3] M) (copies M edgePattern) (M*8+4) :=
    Writer.pattern _ wide (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun _ h => ⟨h.one,by simp [edgePattern,h.zero,h.field]⟩)
      (by simp [Valid,edgePattern,admissible]) stable
  simp only [initialCells,List.append_assoc]
  exact first.seq (leaf.seq ((word _).seq ((field _).seq ((word _).seq (edge.seq (word _))))))

end GraphAlgorithms.Congestion.Network.Extractor
