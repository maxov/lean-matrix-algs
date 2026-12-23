import Algorithms.Graph.MaxFlow.Fixed.Input

/-!
# Resume a fixed maximum-flow program after sampling

Run the hierarchy builder, restore the query above its workspace,
form the solver controls and return the report in original units.
-/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.Fixed
open MatrixAlgorithms MatrixAlgorithms.Workspace RAMLib RAMLib.Algebraic RAMLib.Registers
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Network V E} {w p : ℕ} {u v : V} {ε : ℝ} {s : Machine}
local notation "N" => Fintype.card V
local notation "A" => Fintype.card (Subtype (· ∈ live G.cap))
local notation "B" => G.autoBits
local notation "M" => Fintype.card E
local notation "D₀" => LevelOrder.records N A (B+1)
local notation "R" => approximatorRate (B)

def emitQuery (p : ℕ) : Workspace.Program :=
  .seq (.op (.const 0 (.word p))) <| .seq (.op (.const 1 (.word 1))) (Record.emit 0 1 [85,86,87])

def saveQuery (n m k b p : ℕ) : Workspace.Program :=
  .seq (emitQuery p) (Setup.prepareAt n m k b (p+3) p)

private theorem saveQuery_spec (ep : 0 < ε)
    (input : [s.regs 85,s.regs 86,s.regs 87] = query u v ε)
    (sep : COO.width M+67 ≤ p)
    (room : p+3+Segment.space (LevelOrder.pitch N A (B+1)) ≤ 2^w) :
    ∃ t, ExecWithin w (saveQuery N M A B p) s t (8+(Setup.configTime N B ε+24)) ∧
      OutputsSlice t.mem (p+3) (controls G u v ε) ∧ ∀ j, j < p → t.mem j = s.mem j := by
  have top : p+3 < 2^w := by
    have := Segment.fit (LevelOrder.pitch N A (B+1))
    unfold Segment.space at room
    omega
  have size : N < 2^w := by
    have := Segment.fit (LevelOrder.pitch N A (B+1))
    have : N ≤ (B+1)*N := Nat.le_mul_of_pos_left _ (by omega)
    unfold Segment.space at room
    unfold LevelOrder.pitch Balance.stride LevelOrder.records at *
    omega
  let d := (s.set 0 (.inl p)).set 1 (.inl 1)
  obtain ⟨a,go,_,data,_,keep⟩ :=
    Record.emit_spec (s := d) (ptr := 0) (one := 1) (p := p) [85,86,87]
      rfl rfl (by decide) (by decide) top input (query_valid size)
  obtain ⟨t,run,out,mem,_⟩ := Setup.prepareAt_spec ep data.slice (by omega) le_rfl (by omega) room
  have init : Exec w (emitQuery p) s a 8 := by
    unfold emitQuery
    exact thenDo 7 (exec_word (by omega : p < 2^w)) <|
      thenDo 6 (exec_word (by omega : 1 < 2^w)) go
  exact ⟨_,init.within.seq run,out,fun j hj =>
    (mem _ (by omega)).trans (keep _ (.inl hj))⟩

def solve (builder : Code real 25) (n m k b p q : ℕ) : Workspace.Program :=
  .seq (rename builderRegs (finishUsing builder)) <|
  .seq (saveQuery n m k b p)
    (post n m k b (p+3) q (LevelOrder.records n k (b+1)))

variable (G) in
def continuation := solve G.approximatorCode N M A B (saveBase G) G.hierarchyBase

def solveTime (n m k b : ℕ) (ε : ℝ) :=
  let y := Setup.inverse ε
  finishCost n k b (approximatorRate b) +
    ((8+(Setup.configTime n b ε+24)) +
      postTime n m k b (LevelOrder.records n k (b+1)) (lengthScale b y) b (stages b y))

theorem solve_spec {before : ℕ → ℕ ⊕ ℝ} {y : Online.Flat.Exit 24}
    (ne : u ≠ v) (pos : 0 < ε) (hi : ε ≤ 1)
    (raw : G.RawOutput (Fintype.equivFin V) R y before)
    (state : view (localReg 64) s = y.2)
    (input : [s.regs 85,s.regs 86,s.regs 87] = query u v ε)
    (room : limit G+3 < 2^w) :
    ∃ t, ExecWithin w (continuation G) s t (solveTime N M A B ε) ∧
      real.validMove w (t.regs 4) = true ∧ Result G u v ε (t.regs 4,t) := by
  let p := saveBase G
  have keep : G.reserved ≤ p := le_max_left ..
  have sep : COO.width M+67 ≤ p := (le_max_left ..).trans (le_max_right ..)
  have low : G.hierarchyBase+(B+1)*N ≤ p :=
    (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have conf : p+3+Segment.space (LevelOrder.pitch N A (B+1)) ≤ 2^w := by
    have bound := Segment.space_le (LevelOrder.pitch N A (B+1))
    unfold LevelOrder.pitch at bound ⊢
    unfold limit at room
    unfold p
    omega
  have top : endAt (p+3) N A (B+1) < 2^w := by
    unfold limit endAt ownerBase at room
    unfold endAt ownerBase p
    omega
  have fit : G.approximatorLimit < 2^w := by
    have bound := G.limit_le_reserved.trans keep
    unfold endAt ownerBase at top
    omega
  obtain ⟨d,run,regs,_,compact,ps,len,ok,rows⟩ :=
    build_spec (z := s) (xs := []) raw state fit keep (by simp [OutputsSlice])
  obtain ⟨a,go,args,mem⟩ := saveQuery_spec pos
    (s := d) (u := u) (v := v)
    (by rw [regs 85 (by decide),regs 86 (by decide),regs 87 (by decide)]; exact input)
    sep conf
  have data := Record.keepSlice (other := a.mem) compact (by
    intro j _ hj
    rw [compact_length.2,compact_end] at hj
    unfold reserved at keep
    exact mem _ (by omega))
  have table := Record.keepSlice (other := a.mem) rows (by
    intro j _ hj
    rw [Record.cells_length _ (Refinement.row_length _),len] at hj
    exact mem _ (by omega))
  obtain ⟨t,finish,out⟩ := solve_on_pages ne pos hi len ok args data table (Nat.le_add_right _ _) top
  exact ⟨_,run.seq (go.seq finish),out⟩

end GraphAlgorithms.Congestion.Network.MaxFlow.Fixed
