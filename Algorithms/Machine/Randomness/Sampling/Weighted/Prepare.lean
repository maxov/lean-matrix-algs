module
public import Algorithms.Machine.Randomness.Sampling.Weighted.Scan
public import Algorithms.Machine.Randomness.Sampling.Words.Client

@[expose] public section
namespace RAMLib.Weighted
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic RAMLib.Random
open Sampler (D Block)
noncomputable section
variable {w d i R : ℕ} {s t : D} {v : Fin d → ℝ} {z : Fin R}

def front (v : Fin d → ℝ) (R : ℕ) : Words.Output :=
  .inl d :: .inl R :: List.ofFn (fun j => .inr (v j))

def beginScan : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.load 2 0)) <|
  .seq (.op (.const 4 (.word 2))) <| .seq (.op (.const 3 (.word 0)))
    (.op (.const 5 (.rational 0)))

theorem begin_spec (h : OutputsSlice s.mem 0 (front v R)) (zero : s.regs 0 = .inl 0)
    (fit : 2+d+1 < 2^w) :
    ∃ t, Exec w beginScan s t 5 ∧ Scan v 0 t ∧ t.mem 1 = .inl R ∧ t.mem = s.mem := by
  rw [front,outputsSlice_cons,outputsSlice_cons] at h
  refine ⟨_,thenDo 4 (exec_word (by omega)) <|
    thenDo 3 (exec_read (a := 0) (v := .inl d) (by exact zero) (by exact h.1) (by omega)
      (decide_eq_true (by omega : d < 2^w))) <|
    thenDo 2 (exec_word (by omega)) <|
    thenDo 1 (exec_word (by omega)) exec_zero,
    ⟨rfl,rfl,rfl,rfl,?_,?_,fun _ he => by omega⟩,h.2.1,rfl⟩
  · rw [show cumulative v 0 = 0 by simp [cumulative]]; rfl
  intro j
  have atj := h.2.2 j.val (by simp)
  rw [List.getElem_ofFn] at atj
  exact atj

/-- Convert one generated word into the lower and upper mass thresholds.
Register 10 points to the word and is reused as the output pointer. -/
def thresholds : Block :=
  .seq (.op (.alu .wordAdd 10 ![4,2])) <| .seq (.op (.load 11 10)) <|
  .seq (.op (.alu .wordAdd 7 ![11,1])) <| .seq (.op (.load 9 1)) <|
  .seq (.op (.alu .toField 9 ![9])) <| .seq (.op (.alu .toField 11 ![11])) <|
  .seq (.op (.alu .toField 7 ![7])) <| .seq (.op (.alu .div 11 ![11,9])) <|
  .seq (.op (.alu .div 7 ![7,9])) <| .seq (.op (.alu .mul 11 ![11,5])) <|
  .seq (.op (.alu .mul 7 ![7,5])) <| .seq (.op (.const 3 (.word 0)))
    (.op (.const 5 (.rational 0)))

theorem thresholds_spec (h : Scan v d s) (alpha : s.mem 1 = .inl R)
    (src : s.mem (2+d) = .inl z.val) (fit : 2+d+1 < 2^w) (wide : R < 2^w) :
    ∃ t, Exec w thresholds s t 13 ∧ Scan v 0 t ∧ t.regs 7 = .inr (upper v z) ∧
      t.regs 11 = .inr (lower v z) ∧ t.regs 10 = .inl (2+d) := by
  have nz : (R:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt z.isLt).ne'
  have u : (↑(z.val+1:ℕ):ℝ) / R = edge z := by simp [edge]
  have m : s.regs 5 = .inr (∑ i, v i) := by simpa [cumulative] using h.mass
  refine ⟨_,thenDo 12 (exec_wordAdd h.base h.len (by omega)) <|
    thenDo 11 (exec_read (a := 2+d) (v := .inl z.val) rfl (by exact src) (by omega)
      (decide_eq_true (z.isLt.trans wide))) <|
    thenDo 10 (exec_wordAdd (u := z.val) (v := 1) rfl (by exact h.one) (by omega)) <|
    thenDo 9 (exec_read (a := 1) (v := .inl R) (by exact h.one) (by exact alpha)
      (by omega) (decide_eq_true wide)) <|
    thenDo 8 (exec_toField (i := R) rfl wide) <|
    thenDo 7 (exec_toField (i := z.val) rfl (by omega)) <|
    thenDo 6 (exec_toField (i := z.val+1) rfl (by omega)) <|
    thenDo 5 (exec_div (x := (z.val:ℝ)) (y := R) rfl rfl nz) <|
    thenDo 4 (exec_div (x := ((z.val+1:ℕ):ℝ)) (y := R) rfl rfl nz) <|
    thenDo 3 (exec_mul (x := point z) (y := ∑ i, v i) rfl (by exact m)) <|
    thenDo 2 (exec_mul (x := edge z) (y := ∑ i, v i) (by rw [← u]; rfl) (by exact m)) <|
    thenDo 1 (exec_word (by omega)) exec_zero,
    ⟨h.one,h.len,rfl,h.base,?_,h.data,fun _ he => by omega⟩,rfl,rfl,rfl⟩
  rw [show cumulative v 0 = 0 by simp [cumulative]]; rfl

end
end RAMLib.Weighted
