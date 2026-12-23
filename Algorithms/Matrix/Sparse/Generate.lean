import Computation.Record.Arrays
import Algorithms.Matrix.Sparse.Encoding

/-! Generate the three length-prefixed arrays of a sparse coordinate
matrix directly from a resident source. The same argument registers
and source data remain available through all three passes. -/
noncomputable section
namespace MatrixAlgorithms.COO.Generate
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {m n z lo hi w b : ℕ} {I : D → Prop} {s : D} {P : Reg → Prop}

structure Source (w z lo hi : ℕ) (I : D → Prop) (P : Reg → Prop) : Prop where
  spare : ∀ j, P j → j ≠ 3 ∧ j ≠ 10
  fixed : P 1 ∧ P 2 ∧ P 4
  wide : hi < 2^w
  small : z < 2^w
  read : ∀ s, I s → Bounds s z
  stable : ∀ s t, I s → (∀ i, P i → i ≠ 4 → t.regs i = s.regs i) →
      (∀ j, j < lo ∨ hi ≤ j → t.mem j = s.mem j) → I t

structure Entry (w : ℕ) (I : D → Prop) (P : Reg → Prop) (f : Fin z → ℕ ⊕ ℝ)
    (step : Block) (b : ℕ) : Prop where
  valid : ∀ i, admissible w (f i) = true
  pure : readOnly step
  eval : ∀ (i : Fin z) d, I d → d.regs 3 = .inl i.val → ∃ e,
    Exec w step d e b ∧ e.regs 8 = f i ∧ e.regs 3 = .inl i.val ∧
      (∀ j, P j → e.regs j = d.regs j) ∧ e.mem = d.mem

def column (step : Block) : Block :=
  .seq (Record.emit 4 1 [2]) (Record.appendComputed slots step)

theorem column_spec {step : Block} {f : Fin z → ℕ ⊕ ℝ}
    (h : Source w z lo hi I P) (e : Entry w I P f step b) :
    Record.Writer w 4 lo hi I (column step) (.inl z :: List.ofFn f) (2+(z*(b+5)+4)) := by
  have head : Record.Writer w 4 lo hi I (Record.emit 4 1 [2]) [.inl z] 2 :=
    Record.Writer.emit h.wide (by decide) (by decide)
      (fun s hs => ⟨(h.read s hs).one,by simp [(h.read s hs).len]⟩)
      (by simp [Record.Valid,admissible,h.small])
      (fun s t hs keep => h.stable s t hs (fun j _ hj => keep j hj))
  exact head.seq (Record.Writer.tabulate slots P h.spare h.fixed h.wide
    (fun s hs => ⟨(h.read s hs).one,(h.read s hs).len⟩) e.valid h.stable e.pure e.eval)

def program (row col val : Block) : Block := .seq (column row) (.seq (column col) (column val))

theorem program_spec {A : COO m n z} {r c v : Block} {x y : ℕ}
    (h : Source w z lo hi I P)
    (row : Entry w I P (fun i => .inl (A.row i).val) r b)
    (col : Entry w I P (fun i => .inl (A.col i).val) c x)
    (val : Entry w I P (fun i => .inr (A.value i)) v y)
    (src : I s) (dst : s.regs 4 = .inl lo) (fit : lo+height z ≤ hi) :
    ∃ t, ExecWithin w (program r c v) s t (z*(b+x+y+15)+18) ∧
      OutputsSlice t.mem lo (triplesEnc.encode A.triples) ∧ Outside s t lo (height z) := by
  have go := (column_spec h row).seq ((column_spec h col).seq (column_spec h val))
  have eq : triplesEnc.encode A.triples =
      (.inl z :: List.ofFn fun i => Sum.inl (β := ℝ) (A.row i).val) ++
      ((.inl z :: List.ofFn fun i => Sum.inl (β := ℝ) (A.col i).val) ++
        (.inl z :: List.ofFn fun i => Sum.inr (α := ℕ) (A.value i))) := by
    change indexEnc.encode (indices A.row) ++
      (indexEnc.encode (indices A.col) ++ vectorEnc.encode (List.ofFn A.value)) = _
    rw [index_cells,index_cells,vector_cells]
  rw [← eq] at go
  obtain ⟨t,run,_,_,out,rest⟩ := go lo s le_rfl (by rwa [triples_length]) src dst
  rw [triples_length] at rest
  exact ⟨t,run.mono (by simp only [Nat.mul_add]; omega),out,rest⟩

end MatrixAlgorithms.COO.Generate
