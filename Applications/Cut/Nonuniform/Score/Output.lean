import Applications.Cut.Nonuniform.Score.Bit

/-! Write the indicator backward, shifting entries one cell to the right.
This leaves room for the length word, including for the very last row. -/
namespace SC.Scores
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic MatrixAlgorithms.Dense
variable {n w p q r : ℕ} {C D : Fin n → Fin n → ℚ} {f : Fin n → ℚ} {s d : State} {t : ℚ}
variable {S : Finset (Fin n)}

def emit : Block :=
  .seq (.op (.alu .wordSub 4 ![3,1])) <| .seq bit <|
  .seq (storeAt 11 12 26 3) (.op (.copy 3 4))

def output : Block :=
  .seq pointOutput <| .seq (.op (.copy 3 2)) <|
  .seq (.loop (belowLength 0 3) emit) (.op (.store 26 2))

private structure Progress (S : Finset (Fin n)) (p j : ℕ) (a : State) : Prop where
  ptr : a.regs 26 = .inl p
  base : a.regs 0 = .inl 0
  one : a.regs 1 = .inl 1
  len : a.regs 2 = .inl n
  zero : a.regs 8 = .inr 0
  index : a.regs 3 = .inl j
  le : j ≤ n
  before : ∀ i : Fin n, i.val < j → Readable a p S i
  after : ∀ i : Fin n, j ≤ i.val → a.mem (p+1+i.val) = .inr (indicator S i)

private theorem emit_spec {j : ℕ} (h : Progress S p (j+1) s) (fit : p+n < 2^w) :
    ∃ d, ExecWithin w emit s d 10 ∧ Progress S p j d := by
  have le := h.le
  let i : Fin n := ⟨j,le⟩
  have down := exec_wordSub (dst := 4) h.index h.one (show j+1 < 2^w by omega) (by omega)
  have read : Readable (s.set 4 (.inl j)) p S i :=
    (h.before i (by exact Nat.lt_succ_self j)).keep rfl rfl rfl
  obtain ⟨b,run,val⟩ := bit_spec i read h.ptr rfl h.zero fit
  have fr := Frame.scratch run {11} (by decide)
  have write := exec_storeFieldAt (tmp := 12) ((fr.reg 26 (by decide)).trans h.ptr)
    ((fr.reg 3 (by decide)).trans h.index) (show p+(j+1) < 2^w by omega) (by decide) val
  let v := (b.set 12 (.inl (p+(j+1)))).write (p+(j+1)) (.inr (indicator S i))
  have move := exec_copy (s := v) (a := 4) (dst := 3) (n := j)
    (fr.reg 4 (by decide)) (show j < 2^w by omega)
  refine ⟨_,down.within.seq (run.seq (write.within.seq move.within)),
    (fr.reg 26 (by decide)).trans h.ptr,(fr.reg 0 (by decide)).trans h.base,
    (fr.reg 1 (by decide)).trans h.one,(fr.reg 2 (by decide)).trans h.len,
    (fr.reg 8 (by decide)).trans h.zero,rfl,by omega,?_,?_⟩
  · intro l lt
    apply (h.before l (by omega)).keep (d := v.set 3 (.inl j)) (fr.reg 23 (by decide)) (fr.reg 25 (by decide))
    simp only [v,Data.set,Data.write,fr.mem_eq]
    exact Function.update_of_ne (show p+l.val ≠ p+(j+1) by omega) _ _
  · intro l lo
    by_cases eq : j = l.val
    · obtain rfl : i = l := Fin.ext eq
      simp [v,Data.set,Data.write,show p+1+i.val = p+(j+1) by omega]
    · simp [v,Data.set,Data.write,fr.mem_eq,show p+1+l.val ≠ p+(j+1) by omega,h.after l (by omega)]

def outputCost (n : ℕ) := 3+(1+((n*(10+2)+2)+1))

theorem output_spec (old : Winner s w C D S) (base : s.regs 0 = .inl 0)
    (one : s.regs 1 = .inl 1) (len : s.regs 2 = .inl n) (zero : s.regs 8 = .inr 0)
    (fit : n < 2^w) :
    ∃ d, ExecWithin w output s d (outputCost n) ∧
      slice 26 Rational.vector w (List.ofFn (indicator S)) d := by
  obtain ⟨a,p,start,ptr,room,h⟩ := pointOutput_spec old zero fit
  have fr := Frame.scratch start {26} (by decide)
  have move := exec_copy (dst := 3) ((fr.reg 2 (by decide)).trans len) fit
  have init : Progress S p n (a.set 3 (.inl n)) :=
    ⟨ptr,(fr.reg 0 (by decide)).trans base,(fr.reg 1 (by decide)).trans one,
      (fr.reg 2 (by decide)).trans len,(fr.reg 8 (by decide)).trans zero,rfl,le_rfl,
      fun i _ => (h i).keep rfl rfl rfl,fun i hi => False.elim (i.isLt.not_ge hi)⟩
  have step (i : ℕ) (b : State) (inv : Progress S p i b) (pos : 0 < i) :
      ∃ j d, ExecWithin w emit b d 10 ∧ Progress S p j d ∧ j < i := by
    cases i with
    | zero => omega
    | succ j =>
      obtain ⟨d,run,hd⟩ := emit_spec inv room
      exact ⟨j,d,run,hd,by omega⟩
  obtain ⟨i,b,run,inv,stop⟩ := descend 0 3 (show 0 < 2^w from Nat.two_pow_pos _) id (Progress S p)
    (fun _ _ a => ⟨a.base,a.index,a.le.trans_lt fit⟩) init step
  have header := Exec.store (k := w) (x := b) (addr := 26) (src := 2) (a := p)
    (by simp [model,address,inv.ptr,show p < 2^w by omega])
    (by simp [model,admissible,inv.len,fit])
  refine ⟨_,start.seq (move.within.seq (run.seq header.within)),vectorResult inv.ptr room ?_ ?_⟩
  · simp [Data.write,inv.len]
  · intro j
    simp [Data.write,show p+1+j.val ≠ p by omega,inv.after j (by omega)]

end SC.Scores
