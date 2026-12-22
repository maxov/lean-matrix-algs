import Algorithms.Graph.FairFlow.ApplyLayers
import Algorithms.Matrix.Vector.Broadcast

/-! Convert active membership to removed membership in the same
regional order. This is the initial accumulator for pruning. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} [Fintype V] [DecidableEq V] {A W : Finset V} {s : D} {w z r : ℕ}
local notation "N" => Fintype.card V

def flipFlags : Block :=
  .seq (.op (.const 7 (.rational 1))) (Scalar.subFrom.broadcast 5)

theorem flipFlags_spec (h : Kernel.Bounds s A.card)
    (dst : s.regs 4 = .inl r) (src : s.regs 5 = .inl z)
    (safe : z+A.card ≤ r ∨ r ≤ z) (fit : r+A.card < 2^w) (addr : z+A.card < 2^w)
    (active : OutputsSlice s.mem z (flags A W)) :
    ∃ t, ExecWithin w flipFlags s t (A.card*9+4) ∧
      OutputsSlice t.mem r (flags A (A \ W)) ∧
      (∀ j ∈ ([0,1,22] : List Reg), t.regs j = s.regs j) ∧
      Kernel.Outside s t r A.card := by
  let v := s.set 7 (.inr 1)
  have unit : Exec (M := real) w (.op (.const 7 (.rational 1))) s v 1 := exec_one
  have sz := Fintype.card_coe A
  have head : Kernel.Bounds v (Fintype.card ↥A) := ⟨h.one,by rw [sz]; exact h.len⟩
  have col : OutputsSlice v.mem z (flags A W) := active
  obtain ⟨t,go,_,out,k,rest⟩ := Scalar.subFrom.broadcast_spec (w := w) (src := 5) (q := z)
    (p := r) (c := 1) head dst src (by decide) rfl (by omega) (by omega) (by omega)
    (by omega) ((column_iff _).mp col)
  rw [sz] at go rest
  refine ⟨t,(unit.seq go).within.mono (by change 1+(1+(A.card*9+2)) ≤ _; omega),
    ?_,?_,rest⟩
  · rw [flags,column_iff]
    convert out using 1
    funext j
    simp [Function.comp,COO.pack,physical]
    split <;> simp
  intro j hj
  simp at hj
  rcases hj with rfl|rfl|rfl <;> exact k _ (by decide)

def removedColumn : Block :=
  .seq (.op (.alu .wordSub 5 ![18,3])) (.seq (.op (.alu .wordAdd 4 ![22,2])) flipFlags)

def survivingColumn : Block :=
  .seq (.op (.alu .wordSub 4 ![18,3])) (.seq (.op (.alu .wordAdd 5 ![22,2])) flipFlags)

theorem removedColumn_spec (h : Kernel.Bounds s A.card) (len : s.regs 3 = .inl N)
    (tmp : s.regs 18 = .inl (z+N)) (supply : s.regs 22 = .inl r)
    (gap : z+N ≤ r) (fit : r+A.card+A.card < 2^w)
    (active : OutputsSlice s.mem z (flags A W)) :
    ∃ t, ExecWithin w removedColumn s t (A.card*9+6) ∧
      OutputsSlice t.mem (r+A.card) (flags A (A \ W)) ∧
      (∀ j ∈ ([0,1,22] : List Reg), t.regs j = s.regs j) ∧
      Kernel.Outside s t (r+A.card) A.card := by
  have src := exec_wordSub (dst := 5) (w := w) tmp len (by omega) (by omega)
  rw [Nat.add_sub_cancel] at src
  let d := s.set 5 (.inl z)
  have dst := exec_wordAdd (x := d) (a := 22) (b := 2) (u := r) (v := A.card)
    (dst := 4) supply h.len (by omega : r+A.card < 2^w)
  let u := d.set 4 (.inl (r+A.card))
  have := card_le_univ A
  obtain ⟨t,go,out,keep,rest⟩ := flipFlags_spec (s := u) (w := w) (r := r+A.card)
    (z := z) ⟨h.one,h.len⟩ rfl rfl (by omega) fit (by omega) active
  refine ⟨t,(src.within.seq (dst.within.seq go)).mono (by omega),out,?_,rest⟩
  intro j hj
  rw [keep j hj]
  simp at hj
  rcases hj with rfl|rfl|rfl <;> rfl

theorem survivingColumn_spec (h : Kernel.Bounds s A.card) (len : s.regs 3 = .inl N)
    (tmp : s.regs 18 = .inl (z+N)) (supply : s.regs 22 = .inl r)
    (gap : z+N ≤ r) (fit : r+A.card+A.card < 2^w)
    (active : OutputsSlice s.mem (r+A.card) (flags A W)) :
    ∃ t, ExecWithin w survivingColumn s t (A.card*9+6) ∧
      OutputsSlice t.mem z (flags A (A \ W)) ∧
      (∀ j ∈ ([0,1,22] : List Reg), t.regs j = s.regs j) ∧
      Kernel.Outside s t z A.card := by
  have src := exec_wordSub (dst := 4) (w := w) tmp len (by omega) (by omega)
  rw [Nat.add_sub_cancel] at src
  let d := s.set 4 (.inl z)
  have dst := exec_wordAdd (x := d) (a := 22) (b := 2) (u := r) (v := A.card)
    (dst := 5) supply h.len (by omega : r+A.card < 2^w)
  let u := d.set 5 (.inl (r+A.card))
  have := card_le_univ A
  obtain ⟨t,go,out,keep,rest⟩ := flipFlags_spec (s := u) (w := w) (r := z)
    (z := r+A.card) ⟨h.one,h.len⟩ rfl rfl (by omega) (by omega) fit active
  refine ⟨t,(src.within.seq (dst.within.seq go)).mono (by omega),out,?_,rest⟩
  intro j hj
  rw [keep j hj]
  simp at hj
  rcases hj with rfl|rfl|rfl <;> rfl

end GraphAlgorithms.Congestion.Network.Traversal
