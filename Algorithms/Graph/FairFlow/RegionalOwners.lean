import Algorithms.Graph.FairFlow.AnchorRows

/-! Use one page for the local labels and one for shifted owner
indices. All levels share the same scratch table above both pages. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : Network V E}
    {w p q r a : ℕ} {s : D} {ps : List (V → V)} {U : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V

variable {z : ℕ}

def openOwners : Block :=
  .seq (.op (.copy 4 16)) <| .seq (.op (.alu .wordMul 13 ![18,12]))
    (.op (.alu .wordAdd 13 ![6,13]))

def ownerProgram : Block :=
  .seq openOwners (.seq (Levels.restrictScan 3) anchorRows)

def ownerTime (n k : ℕ) :=
  3+((k+1)*(n*20+22)+2+((k+1)*((n+3)*8+12)+(n+3)*6+21))

theorem ownerProgram_spec (data : TestTables G ps r w s.mem) (pos : 0 < N)
    (head : Bounds s U.card) (zero : s.regs 0 = .inl 0)
    (indices : s.regs 5 = .inl q) (keys : s.regs 6 = .inl r) (table : s.regs 7 = .inl a)
    (stride : s.regs 12 = .inl N) (raw : s.regs 16 = .inl z) (dest : s.regs 17 = .inl p)
    (len : s.regs 18 = .inl (ps.length+1))
    (lo : q+U.card ≤ z) (sep : z+(ps.length+1)*(U.card+3) ≤ p)
    (room : p+(ps.length+2)*(U.card+4) ≤ a) (hi : a+N ≤ r)
    (input : OutputsSlice s.mem q (Network.vertices enumV U)) :
    ∃ t, ExecWithin w ownerProgram s t (ownerTime U.card ps.length) ∧
      OutputsSlice t.mem p (ownerRows U ps) ∧
      ∀ j, j < z ∨ p+(ps.length+2)*(U.card+4) ≤ j → j < a ∨ a+N ≤ j → t.mem j = s.mem j := by
  have fit := data.fit
  have small := Nat.le_mul_of_pos_right (ps.length+1) pos
  let d := ((s.set 4 (.inl z)).set 13 (.inl ((ps.length+1)*N))).set 13 (.inl (r+(ps.length+1)*N))
  have init : Exec w openOwners s d 3 := by
    unfold openOwners
    exact thenDo 2 (exec_copy raw (by omega : z < 2^w)) <|
      thenDo 1 (exec_wordMul (i := ps.length+1) (j := N) (by exact len) (by exact stride)
        (by omega) (by omega) (by omega))
        (exec_wordAdd (u := r) (v := (ps.length+1)*N) (by exact keys) rfl (by omega))
  obtain ⟨u,scan,rows,keep,fr⟩ := restrictRows (s := d) (p := z) data pos ⟨head.one,head.len⟩
    rfl indices keys table stride rfl (by omega) lo hi input
  have b : Bounds u U.card :=
    ⟨(keep 1 (by decide) (by decide) (by decide)).trans head.one,
      (keep 2 (by decide) (by decide) (by decide)).trans head.len⟩
  obtain ⟨t,run,out,rest⟩ := anchorRows_spec b
    ((keep 0 (by decide) (by decide) (by decide)).trans zero)
    ((keep 16 (by decide) (by decide) (by decide)).trans raw)
    ((keep 17 (by decide) (by decide) (by decide)).trans dest)
    ((keep 18 (by decide) (by decide) (by decide)).trans len) sep
    (by omega : p+(ps.length+2)*(U.card+4) < 2^w) rows
  exact ⟨t,init.within.seq (scan.seq run),out,fun i h g =>
    (rest i (by omega)).trans (fr i (by omega) g)⟩

end GraphAlgorithms.Congestion.Network.Regional
