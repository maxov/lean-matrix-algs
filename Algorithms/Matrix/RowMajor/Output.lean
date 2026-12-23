import Algorithms.Matrix.RowMajor.Layout

/-! Shared result header for a materialized transpose or matrix product. -/
namespace MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

variable {s : D} {m n p w : ℕ}

def putWord (src : Reg) : Block :=
  .seq (.op (.store 4 src)) (.op (.alu .wordAdd 4 ![4,1]))

theorem put_spec {src : Reg} {v : ℕ}
    (dest : s.regs 4 = .inl p) (one : s.regs 1 = .inl 1) (value : s.regs src = .inl v)
    (fit : v < 2^w) (room : p+1 < 2^w) :
    Exec w (putWord src) s ((s.write p (.inl v)).set 4 (.inl (p+1))) 2 := by
  have store := Exec.store (x := s) (k := w) (src := src) (addr := 4) (a := p)
    (by simp [real,model,address,dest,show p < 2^w by omega])
    (by simp [real,model,admissible,value,fit])
  rw [value] at store
  exact store.seq (exec_wordAdd (a := 4) (b := 1) (u := p) (v := 1)
    (by exact dest) (by exact one) room)

def writeHeader : Block := .seq (putWord 13) (.seq (putWord 14) (putWord 2))

structure Output (s : D) (p m n : ℕ) : Prop where
  rows : s.mem p = .inl m
  cols : s.mem (p+1) = .inl n
  len : s.mem (p+2) = .inl (m*n)
  base : s.regs 4 = .inl (p+3)

theorem writeHeader_spec (head : Bounds s (m*n)) (base : s.regs 4 = .inl p)
    (rows : s.regs 13 = .inl m) (cols : s.regs 14 = .inl n)
    (hm : m < 2^w) (hn : n < 2^w) (fit : p+3+m*n < 2^w) :
    ∃ d, Exec w writeHeader s d 6 ∧ Output d p m n ∧
      (∀ i ≠ 4, d.regs i = s.regs i) ∧ Outside s d p 3 := by
  have run := (put_spec base head.one rows hm (by omega : p+1 < 2^w)).seq
    ((put_spec (src := 14) (p := p+1) (v := n) rfl (by exact head.one)
      (by exact cols) hn (by omega)).seq
    (put_spec (src := 2) (p := p+2) (v := m*n) rfl (by exact head.one) (by exact head.len)
      (by omega) (by omega)))
  refine ⟨_,run,⟨?_,?_,?_,rfl⟩,?_,?_⟩
  · simp [Data.write, Data.set]
  · simp [Data.write, Data.set]
  · simp [Data.write, Data.set]
  · intro i hi
    simp [Data.write, Data.set, hi]
  · intro i hi
    simp [Data.write, Data.set, Function.update_of_ne (show i ≠ p by omega),
      Function.update_of_ne (show i ≠ p+1 by omega), Function.update_of_ne (show i ≠ p+2 by omega)]

private theorem put_writes {src : Reg} {W : Set ℕ} (dest : s.regs 4 = .inl p)
    (fit : p < 2^w) (hp : p ∈ W) : WritesIn w (putWord src) s W := by
  rw [putWord, WritesIn, AtOps]
  exact ⟨WritesIn.store (a := p) (by simp [real,model,address,dest,fit]) hp,
    fun _ _ _ => WritesIn.read rfl⟩

theorem writeHeader_writes (head : Bounds s (m*n)) (base : s.regs 4 = .inl p)
    (rows : s.regs 13 = .inl m) (cols : s.regs 14 = .inl n)
    (hm : m < 2^w) (hn : n < 2^w) (fit : p+3+m*n < 2^w) :
    Writes w writeHeader s p 3 := by
  refine AtOps.seq (put_spec base head.one rows hm (by omega : p+1 < 2^w)).within
    (put_writes base (by omega) ?_) <| AtOps.seq
    (put_spec (src := 14) (p := p+1) (v := n) rfl (by exact head.one)
      (by exact cols) hn (by omega)).within
    (put_writes (p := p+1) rfl (by omega) ?_) (put_writes (p := p+2) rfl (by omega) ?_)
  all_goals simp only [Set.mem_Ico]; omega

theorem Output.finish {d t : D} {B : Mat m n} (out : Output d p m n)
    (ptr : t.regs 16 = .inl p) (fit : p+3+m*n < 2^w) (hm : m < 2^w) (hn : n < 2^w)
    (head : Outside s d p 3) (data : Holds t (p+3) (flat B)) (rest : Outside d t (p+3) (m*n)) :
    slice 16 tableEnc w ⟨m,n,B⟩ t ∧ Outside s t p (3+m*n) := by
  refine ⟨table_result ptr fit.le hm hn
    ⟨(rest _ (by omega)).trans out.rows, (rest _ (by omega)).trans out.cols,
      (rest _ (by omega)).trans out.len,data⟩,?_⟩
  intro i hi
  exact (rest _ (by omega)).trans (head _ (by omega))

end
end MatrixAlgorithms.Dense
