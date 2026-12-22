import Algorithms.Machine.Algebraic.WordIndex
import Algorithms.Matrix.Sparse.RecordColumn

/-! Decode interleaved coordinates represented by addresses in an
array with a common base and stride. Values pass through unchanged. -/
noncomputable section
namespace MatrixAlgorithms.COO.Stream
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {V W : Type} {row : V → ℕ} {col : W → ℕ} {xs : List (V × W × ℝ)}
    {p q w a d j k : ℕ} {s : D}

def encoded (a d : ℕ) {α : Type} (key : α → ℕ) := fun i => a+d*key i

def decodeEntry : Block :=
  .seq (Record.read 3 1 [10,11,12]) <| .seq (wordIndex 10 7 8) <|
    .seq (wordIndex 11 7 8) (Record.emit 4 1 [10,11,12])

structure Decoder (a d : ℕ) (s : D) : Prop where
  one : s.regs 1 = .inl 1
  base : s.regs 7 = .inl a
  stride : s.regs 8 = .inl d

theorem decodeEntry_spec (h : Decoder a d s) {v : ℝ}
    (src : s.regs 3 = .inl p) (dst : s.regs 4 = .inl q)
    (pos : 0 < d) (wide : d < 2^w)
    (left : a+d*j < 2^w) (right : a+d*k < 2^w) (fit : p+3 < 2^w) (room : q+3 < 2^w)
    (data : OutputsSlice s.mem p [.inl (a+d*j),.inl (a+d*k),.inr v]) :
    ∃ t, Exec w decodeEntry s t 16 ∧ Decoder a d t ∧ t.regs 3 = .inl (p+3) ∧
      t.regs 6 = s.regs 6 ∧ t.regs 4 = .inl (q+3) ∧
      OutputsSlice t.mem q [.inl j,.inl k,.inr v] ∧ Outside s t q 3 := by
  have packed := (Record.unpack (s := s) (p := p) (tail := [])
    (args := [.inl (a+d*j),.inl (a+d*k),.inr v]) data).1
  obtain ⟨u,read,last,vals,keep,mem⟩ := Record.read_spec [10,11,12] src h.one
    (by decide) (by decide) (by decide) (by decide) fit rfl packed
    (by simp [Record.Valid,admissible,left,right])
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at vals
  have base := (keep 7 (by decide) (by decide)).trans h.base
  have step := (keep 8 (by decide) (by decide)).trans h.stride
  have first := exec_wordIndex vals.1 base step (by decide) left wide pos
  let z := u.set 10 (.inl j)
  have second := exec_wordIndex (s := z) (a := 11) (base := 7) (stride := 8)
    vals.2.1 base step (by decide) right wide pos
  let y := z.set 11 (.inl k)
  have one : y.regs 1 = .inl 1 := (keep _ (by decide) (by decide)).trans h.one
  have ptr : y.regs 4 = .inl q := (keep _ (by decide) (by decide)).trans dst
  have small : j < 2^w := (Nat.le_mul_of_pos_left _ pos).trans_lt (by omega : d*j < 2^w)
  have lt : k < 2^w := (Nat.le_mul_of_pos_left _ pos).trans_lt (by omega : d*k < 2^w)
  obtain ⟨t,put,next,out,regs,fr⟩ := Record.emit_spec (vs := [.inl j,.inl k,.inr v])
    [10,11,12] ptr one (by decide) (by decide) room
    (by simp [y,z,Data.set,vals]) (by simp [Record.Valid,admissible,small,lt])
  exact ⟨t,read.seq (first.seq (second.seq put)),
    ⟨(regs 1 (by decide)).trans one,(regs 7 (by decide)).trans base,(regs 8 (by decide)).trans step⟩,
    (regs 3 (by decide)).trans last,(regs 6 (by decide)).trans (keep 6 (by decide) (by decide)),
    next,out.slice,fun i hi => (fr i hi).trans (congrFun mem i)⟩

end MatrixAlgorithms.COO.Stream
