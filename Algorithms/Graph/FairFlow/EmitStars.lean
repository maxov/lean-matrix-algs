import Algorithms.Graph.FairFlow.ScanSpokes
import Algorithms.Graph.FairFlow.SpokesOn
import Algorithms.Machine.Record.Writer

/-! Compose the three spoke writers using the shared stream
cursor. The input columns can have either game or trim order. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] {G : Network V E}
    {w p q a m : ℕ} {s : D} {U : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
variable {A : Finset V} {c : Option Bool → V → ℝ} {j z : ℕ} {i : Option Bool}
variable {pos : Option Bool → ℕ} {lo hi : ℕ}

def pointer : Option Bool → Reg
  | none => 16
  | some true => 17
  | some false => 23

structure StarInput (A U : Finset V) (q j : ℕ) (c : Option Bool → V → ℝ)
    (pos : Option Bool → ℕ) (s : D) : Prop extends SpokeInput A U q j s where
  count : s.regs 21 = .inl U.card
  ptr : ∀ i, s.regs (pointer i) = .inl (pos i)
  table : SpokesOn A U c pos s.mem

def openSpokes (i : Option Bool) : Block :=
  .seq (.op (.const 3 (.word 0))) <| .seq (.op (.const 2 (.word (hubIndex i).val))) <|
  .seq (.op (.alu .wordAdd 2 ![21,2])) (.op (.copy 10 (pointer i)))

def writeSpokes (i : Option Bool) : Block := .seq (openSpokes i) scanSpokes

theorem writeSpokes_spec (i : Option Bool) (sub : U ⊆ A)
    (fit : N+2 < 2^w) (low : q+N ≤ lo) (keys : j+A.card ≤ lo)
    (weights : ∀ k, pos k+A.card ≤ lo) (room : hi < 2^w) :
    Algebraic.Record.Writer w 4 lo hi (StarInput A U q j c pos) (writeSpokes i)
      (spokeCells U c i) (A.card*18+6) := by
  intro p s lower bound h ptr
  have card := card_le_univ U
  have le := weights i
  let d := (((s.set 3 (.inl 0)).set 2 (.inl (hubIndex i).val)).set 2
    (.inl (U.card+(hubIndex i).val))).set 10 (.inl (pos i))
  have start : Exec w (openSpokes i) s d 4 := by
    unfold openSpokes
    refine thenDo 3 (exec_word (n := 0) (Nat.two_pow_pos _)) <|
      thenDo 2 (exec_word (n := (hubIndex i).val) (by omega)) <|
      thenDo 1 (exec_wordAdd (u := U.card) (v := (hubIndex i).val) (by exact h.count)
        rfl (by omega)) (exec_copy (n := pos i) ?_ (by omega))
    rcases i with _|(_|_) <;> exact h.ptr _
  have input : SpokeInput A U q j d :=
    h.toSpokeInput.keep (Frame.savedList start.within _ rfl) low keys (fun _ _ => rfl)
  obtain ⟨f,data,eq⟩ := h.table i
  obtain ⟨t,run,last,out,fr⟩ := input.scan sub rfl rfl ptr rfl data eq fit
    (by omega) (by omega) (by omega) (bound.trans_lt room)
  have go : ExecWithin w (writeSpokes i) s t (A.card*18+6) := (start.within.seq run).mono (by omega)
  refine ⟨t,go,⟨h.toSpokeInput.keep (Frame.savedList go _ rfl) low keys (fun _ lt => fr _ (by omega)),
    (Frame.saved go 21 rfl).trans h.count,?_,h.table.keep ?_⟩,last,out,fr⟩
  · intro k
    exact (Frame.saved go _ (by rcases k with _|(_|_) <;> rfl)).trans (h.ptr k)
  intro k x _ hx
  have := weights k
  exact fr x (by omega)

def emitStars : Block :=
  .seq (.seq (writeSpokes none) (writeSpokes source)) (writeSpokes sink)

theorem emitStars_spec (sub : U ⊆ A)
    (fit : N+2 < 2^w) (low : q+N ≤ lo) (keys : j+A.card ≤ lo)
    (weights : ∀ k, pos k+A.card ≤ lo) (room : hi < 2^w) :
    Algebraic.Record.Writer w 4 lo hi (StarInput A U q j c pos) emitStars
      ((stars U c).flatMap (recordCells U)) (A.card*54+18) := by
  have col := fun i => writeSpokes_spec (c := c) i sub fit low keys weights room
  rw [stars_records,show A.card*54+18 = A.card*18+6+(A.card*18+6)+(A.card*18+6) by omega]
  exact ((col none).seq (col source)).seq (col sink)

end GraphAlgorithms.Congestion.Network.Regional
