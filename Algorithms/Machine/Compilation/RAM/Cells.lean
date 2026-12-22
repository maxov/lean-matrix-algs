import Algorithms.Machine.Compilation.RAM.WordDivision

/-! A cell has a tag, a unary word and a redundant rational. Unused
components may be arbitrary. All writes use canonical padding. -/
namespace BitComplexity.Wire.RAM
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

variable {X : Type} [Format X]

abbrev Cell := Bool × ℕ × Q
abbrev M := ordered ℚ

namespace Cell

def val (a : Cell) : ℕ ⊕ ℚ := if a.1 then .inr (Q.val a.2.2) else .inl a.2.1

def word (n : ℕ) : Cell := (false,n,Q.ofNat 0)
def field (q : Q) : Cell := (true,0,q)

@[simp] theorem val_word (n) : val (word n) = .inl n := rfl
@[simp] theorem val_field (q) : val (field q) = .inr (Q.val q) := rfl

def literal : Const → Cell
  | .word n => word n
  | .rational q => field ((q.num.toNat,(-q.num).toNat),q.den-1)

theorem val_literal (c : Const) :
    constant (K := ℚ) c = some (val (literal c)) := by
  cases c with
  | word => rfl
  | rational q =>
    have e : (q.num.toNat : ℚ) - ((-q.num).toNat : ℚ) = q.num := by
      exact_mod_cast (show (q.num.toNat : ℤ) - (-q.num).toNat = q.num by omega)
    simp [constant,literal,Q.val,Q.num,Q.den,e,Nat.sub_add_cancel q.den_pos,q.den_ne_zero]

variable {f : X → Cell} {g : X → ℕ} {u : X → Q}

open Proc

def getN (p : Proc f) : Proc (fun x => (f x).2.1) := p.thenDo (snd _ _) |>.thenDo (fst _ _)
def getQ (p : Proc f) : Proc (fun x => (f x).2.2) := p.thenDo (snd _ _) |>.thenDo (snd _ _)

def setN (p : Proc g) : Proc (fun x => word (g x)) :=
  (const X false).pair (p.pair (const _ (Q.ofNat 0)))

def setQ (p : Proc u) : Proc (fun x => field (u x)) :=
  (const X true).pair ((const _ 0).pair p)

end Cell

end
end BitComplexity.Wire.RAM
