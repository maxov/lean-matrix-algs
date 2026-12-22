import Algorithms.Laplacian.Elimination.Theory.Incidence.Digit
import Algorithms.Machine.Memory.Scratch
import Algorithms.Laplacian.Elimination.Theory.Incidence.Discrete.Batch
import Algorithms.Matrix.Vector.Update
import Mathlib.Algebra.Order.Floor.Semifield

/-! Transcribe one strided column of random words. The source alphabet
is R. For an integer z, integer division of Mz by R gives the leading
digit and the remainder divided by R gives the exact fractional field. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Stream
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

open Discrete (ticket)

variable {R M i w p q d stride : ℕ} {s : D}

theorem digit_eq (z : Fin R) (M : ℕ) :
    digit M (ticket z) = z.val*M/R := by
  change ⌊(z.val:ℝ) / R * M⌋₊ = _
  rw [div_mul_eq_mul_div,← Nat.cast_mul,Nat.floor_div_eq_div]

theorem low_eq (z : Fin R) (M : ℕ) :
    (fraction M (ticket z)).val = ((z.val*M % R:ℕ):ℝ) / R := by
  have pos : (0:ℝ) < R := by exact_mod_cast Nat.zero_lt_of_lt z.isLt
  have eq : ((z.val*M%R:ℕ):ℝ) + R*((z.val*M/R:ℕ):ℝ) = z.val*(M:ℝ) := by
    exact_mod_cast Nat.mod_add_div (z.val*M) R
  unfold fraction
  simp only [digit_eq]
  change (z.val:ℝ)/R*M - ((z.val*M/R:ℕ):ℝ) = _
  field_simp
  linarith

def value (head : Bool) (M : ℕ) (z : Fin R) : ℕ ⊕ ℝ :=
  if head then .inl (digit M (ticket z)) else .inr (fraction M (ticket z)).val

def fetch : Block := .seq (.op (.alu .wordMul 8 ![6,3])) <|
    .seq (loadAt 8 8 5 8) (.op (.alu .wordMul 8 ![8,12]))

def encode (head : Bool) : Block := .seq fetch <|
  if head then .op (.alu .wordDiv 8 ![8,7])
  else .seq (.op (.alu .wordMod 8 ![8,7])) <|
    .seq (.op (.alu .toField 8 ![8])) <|
    .seq (.op (.alu .toField 9 ![7])) (.op (.alu .div 8 ![8,9]))

def ticks (head : Bool) := if head then 5 else 8

theorem encode_spec (head : Bool) (z : Fin R)
    (src : s.regs 5 = .inl q) (st : s.regs 6 = .inl stride)
    (size : s.regs 7 = .inl R) (mul : s.regs 12 = .inl M) (idx : s.regs 3 = .inl i)
    (data : s.mem (q+stride*i) = .inl z.val) (room : q+stride*i < 2^w)
    (hw : i < 2^w) (hs : stride < 2^w) (wide : R < 2^w) (small : M < 2^w)
    (fit : R*M < 2^w) :
    ∃ t, Exec w (encode head) s t (ticks head) ∧ t.regs 8 = value head M z ∧
      t.regs 3 = .inl i ∧ Keep s t ∧ t.mem = s.mem := by
  have lt := z.isLt.trans wide
  have pos := Nat.zero_lt_of_lt z.isLt
  have cap := (Nat.mul_le_mul_right M z.isLt.le).trans_lt fit
  obtain ⟨u,run,out⟩ : ∃ u, Exec w fetch s u 4 ∧ u.regs 8 = .inl (z.val*M) := by
    refine ⟨_,thenDo 3 (exec_wordMul st idx hs hw (by omega)) <|
      thenDo 1 (exec_loadWordAt (a := q) (i := stride*i) (by exact src) rfl room lt
        (by exact data)) (exec_wordMul (i := z.val) (j := M) rfl (by exact mul) lt small cap),rfl⟩
  have r := ((Frame.scratch run.within {8} (by decide)).reg 7 (by decide)).trans size
  obtain ⟨t,exec,result⟩ : ∃ t, Exec w (encode head) s t (ticks head) ∧ t.regs 8 = value head M z := by
    cases head
    · refine ⟨_,thenDo 4 run (thenDo 3 (exec_wordMod out r cap wide pos) <|
        thenDo 2 (exec_toField (i := z.val*M%R) rfl ((Nat.mod_lt _ pos).trans wide)) <|
        thenDo 1 (exec_toField (i := R) (by exact r) wide)
          (exec_div (x := ((z.val*M%R:ℕ):ℝ)) (y := R) rfl rfl (by positivity))),?_⟩
      simp only [value,Bool.false_eq_true,↓reduceIte,low_eq]; rfl
    refine ⟨_,thenDo 1 run (exec_wordDiv out r cap wide pos),?_⟩
    simp only [value,↓reduceIte,digit_eq]; rfl
  have frame := Frame.scratch exec.within {8,9} (by cases head <;> decide)
  exact ⟨_,exec,result,(frame.reg 3 (by decide)).trans idx,fun j hj =>
    frame.reg j ((show ∀ i : Reg, Protected i → i ∉ ({8,9} : Set Reg) by decide) _ hj),frame.mem_eq⟩

abbrev Fixed (i : Reg) := i.val ≤ 1 ∨ i = 7 ∨ 13 ≤ i.val

def setup (src dst len mul step : Reg) : Block :=
  .seq (.op (.copy 2 len)) <| .seq (.op (.copy 4 dst)) <|
  .seq (.op (.copy 5 src)) <| .seq (.op (.copy 6 step)) (.op (.copy 12 mul))

def column (head : Bool) (src dst len mul step : Reg) : Block :=
  .seq (setup src dst len mul step) (Kernel.update (encode head))

def columnTime (head : Bool) (d : ℕ) := 5 + (1 + (d * (ticks head + 3 + 2) + 2))

def locations (q stride : ℕ) (z : Fin d → Fin R) (s : D) :=
  ∀ j, s.mem (q+stride*j.val) = .inl (z j).val

theorem column_spec (head : Bool) (z : Fin d → Fin R)
    {src dst len mul step : Reg} (safe : Fixed src ∧ dst ≠ 2 ∧ Fixed len ∧ Fixed mul ∧ Fixed step)
    (one : s.regs 1 = .inl 1) (size : s.regs 7 = .inl R)
    (base : s.regs src = .inl q) (target : s.regs dst = .inl p)
    (num : s.regs len = .inl d) (factor : s.regs mul = .inl M)
    (inc : s.regs step = .inl stride) (data : locations q stride z s)
    (sep : p+d ≤ q) (room : q+stride*d < 2^w)
    (hs : stride < 2^w) (wide : R < 2^w) (small : M < 2^w)
    (fit : R*M < 2^w) :
    ∃ t, Exec w (column head src dst len mul step) s t (columnTime head d) ∧
      (∀ i, Fixed i → t.regs i = s.regs i) ∧ Outside s t p d ∧
      ∀ j, t.mem (p+j.val) = value head M (z j) := by
  have ok : ∀ i : Reg, Fixed i → i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 5 ∧ i ≠ 6 := by decide
  obtain ⟨a,b,c,h,e⟩ := safe
  have setup_run : ∃ u, Exec w (setup src dst len mul step) s u 5 ∧
      u.regs 2 = .inl d ∧ u.regs 4 = .inl p ∧ u.regs 5 = .inl q ∧
      u.regs 6 = .inl stride ∧ u.regs 12 = .inl M := by
    obtain ⟨a2,a4,_,_⟩ := ok _ a
    obtain ⟨e2,e4,e5,_⟩ := ok _ e
    obtain ⟨h2,h4,h5,h6⟩ := ok _ h
    refine ⟨_,thenDo 4 (exec_copy num (by omega)) <|
      thenDo 3 (exec_copy (n := p) (by simpa [Data.set,b] using target) (by omega)) <|
      thenDo 2 (exec_copy (n := q) (by simpa [Data.set,a2,a4] using base) (by omega)) <|
      thenDo 1 (exec_copy (n := stride) (by simpa [Data.set,e2,e4,e5] using inc) hs)
        (exec_copy (n := M) (by simpa [Data.set,h2,h4,h5,h6] using factor) small),
      rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨u,run,hu,pu,qu,st,mu⟩ := setup_run
  have fr := Frame.scratch run.within {2,4,5,6,12} rfl
  have valid (j : Fin d) : admissible w (value head M (z j)) = true := by
    cases head
    · rfl
    simp only [value,↓reduceIte,digit_eq]
    exact decide_eq_true ((Nat.div_le_self _ _).trans_lt
      ((Nat.mul_le_mul_right M (z j).isLt.le).trans_lt fit))
  obtain ⟨t,body,_,out,keep,mem⟩ := updateCells_spec (element := encode head)
    (b := ticks head) valid ⟨(fr.reg 1 (by decide)).trans one,hu⟩ pu
    (by omega) (by omega) (by cases head <;> rfl)
    (by
      intro j u' r
      have bound := Nat.mul_le_mul_left stride j.isLt.le
      exact encode_spec head (z j) ((r.keep 5 (by decide)).trans qu)
        ((r.keep 6 (by decide)).trans st)
        ((r.keep 7 (by decide)).trans ((fr.reg 7 (by decide)).trans size))
        ((r.keep 12 (by decide)).trans mu) r.idx
        ((r.rest _ (by omega)).trans ((congrFun fr.mem_eq _).trans (data j)))
        (by omega) (by omega) hs wide small fit)
  refine ⟨_,run.seq body,?_,fun i hi => (mem i hi).trans (congrFun fr.mem_eq _),out⟩
  intro i hi
  have good : ∀ j : Reg, Fixed j → Protected j ∧ j ∉ ({2,4,5,6,12} : Set Reg) := by decide
  exact (keep i (good i hi).1).trans (fr.reg i (good i hi).2)

end
end GraphAlgorithms.Elim.Incidence.Machine.Stream
