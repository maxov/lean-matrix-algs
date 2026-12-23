import Computation.Algebraic.Formula.Operations
import Computation.Algebraic.Tabulate

/-! Apply a unary field routine in place across a contiguous array.
The word or field parameter in register one is reused at every index. -/
noncomputable section
namespace RAMLib.Algebraic.Formula.Unary
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n k p w : ℕ} {s : Data real 15} {f : Unary}

def scan : Tabulate 15 := ⟨10,11,12,13,0,14,by decide,by decide⟩
def prefixBank := Registers.initial (show 10 ≤ 15 by decide)
def body (code : Code real 10) : Code real 15 :=
  .seq (loadAt 0 14 13 10) (Registers.rename prefixBank code)
def element (f : Unary) := body f.code
def map (f : Unary) := scan.program f.element
def mapCost (f : Unary) (k n : ℕ) := 1+(n*(2+f.cost k+3+2)+2)
def keep (i : Fin 15) := i = 1 ∨ i = 11 ∨ i = 12 ∨ i = 13

/-- Lifting a read-only routine with one fixed parameter. Its representation
can be a word or a field value, depending on the routine. -/
theorem apply_spec {code : Code real 10} {c : ℕ} {eval : ℝ → ℝ} {param : ℕ ⊕ ℝ}
    (run : ∀ {x : ℝ} {s : Data real 10}, s.regs 0 = .inr x → s.regs 1 = param →
      ∃ t, Exec w code s t c ∧ t.regs 0 = .inr (eval x) ∧ t.regs 1 = param ∧ t.mem = s.mem)
    (pure : readOnly (body code))
    (lim : s.regs 1 = param) (len : s.regs 11 = .inl n) (one : s.regs 12 = .inl 1)
    (base : s.regs 13 = .inl p) (fit : n < 2^w) (room : p+n ≤ 2^w)
    (x : Fin n → ℝ) (input : ∀ j, s.mem (p+j.val) = .inr (x j)) :
    ∃ t, Exec w (scan.program (body code)) s t (1+(n*(2+c+3+2)+2)) ∧
      WritesIn w (scan.program (body code)) s (Set.Ico p (p+n)) ∧
      (∀ j, t.mem (p+j.val) = .inr (eval (x j))) ∧
      (∀ i, keep i → t.regs i = s.regs i) ∧
      (∀ a, a < p ∨ p+n ≤ a → t.mem a = s.mem a) := by
  refine scan.spec keep (z := fun i => .inr (eval (x i))) ?_ ?_ (fun _ => rfl)
    one len base fit room pure ?_
  · rintro i (rfl|rfl|rfl|rfl) <;> decide
  · simp [keep,scan]
  intro j d inv
  have hd := (inv.keep 13 (by simp [keep])).trans base
  have count := (inv.keep 1 (by simp [keep])).trans lim
  have cell := (inv.rest _ (Or.inr le_rfl)).trans (input j)
  have get := exec_loadFieldAt (dst := 0) (tmp := 14) hd inv.idx
    (show p+j.val < 2^w by omega) cell
  let u := (d.set 14 (.inl (p+j.val))).set 0 (.inr (x j))
  obtain ⟨v,h,val,b,c⟩ := run (s := Registers.view prefixBank u) (x := x j) rfl count
  obtain ⟨t,ex,eq,rest⟩ := Registers.invoke (x := u) (by decide : 10 ≤ 15) h
  have read (i : Fin 10) := congrArg (fun z => z.regs i) eq
  refine ⟨_,get.seq ex,(read 0).trans val,(rest 10 (by decide)).trans inv.idx,?_,
    (congrArg Data.mem eq).trans c⟩
  rintro i (rfl|rfl|rfl|rfl)
  · exact ((read 1).trans b).trans count.symm
  · exact rest 11 (by decide)
  · exact rest 12 (by decide)
  · exact rest 13 (by decide)

theorem map_spec (pure : readOnly f.element)
    (lim : s.regs 1 = .inl k) (len : s.regs 11 = .inl n) (one : s.regs 12 = .inl 1)
    (base : s.regs 13 = .inl p) (wide : 1 < 2^w) (terms : k < 2^w)
    (fit : n < 2^w) (room : p+n ≤ 2^w)
    (x : Fin n → ℝ) (input : ∀ j, s.mem (p+j.val) = .inr (x j)) :
    ∃ t, Exec w f.map s t (f.mapCost k n) ∧ WritesIn w f.map s (Set.Ico p (p+n)) ∧
      (∀ j, t.mem (p+j.val) = .inr (f.eval k (x j))) ∧
      (∀ i, keep i → t.regs i = s.regs i) ∧
      (∀ a, a < p ∨ p+n ≤ a → t.mem a = s.mem a) := by
  exact apply_spec (code := f.code) (eval := f.eval k) (c := f.cost k)
    (fun a b => f.spec a b wide terms) pure lim len one base fit room x input

end RAMLib.Algebraic.Formula.Unary
