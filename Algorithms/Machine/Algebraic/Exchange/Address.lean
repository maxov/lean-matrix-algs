module
public import Algorithms.Machine.Algebraic.Exchange.State

/-! Use the last register for both comparison constants and the
result. The original address register stays available throughout. -/
@[expose] public section
namespace RAMLib.Algebraic.Exchange
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
local notation "M" => model K less
variable {w r p q k j n : ℕ} {x y : Data (model K less) r} {s t : Data (model K less) (r+1)}
variable {a : Fin r}

local notation "tmp" => Fin.last r

def check (a : Fin r) (n : ℕ) (yes no : Code M (r+1)) : Code M (r+1) :=
  .seq (.op (.const tmp (.word n))) (.branch (belowLength (low r a) tmp) yes no)

def translate (p q k : ℕ) (a : Fin r) : Code M (r+1) :=
  let copy : Code M (r+1) := .op (.copy tmp (low r a))
  let delta : Code M (r+1) := .op (.const tmp (.word (q-p)))
  check a q
    (check a p copy (check a (p+k)
      (.seq delta (.op (.alu .wordAdd tmp ![low r a,tmp]))) copy))
    (check a (q+k) (.seq delta (.op (.alu .wordSub tmp ![low r a,tmp]))) copy)

def Computes (w p q k : ℕ) (x : Data M r) (s : Data M (r+1)) (c : Code M (r+1)) (j n : ℕ) :=
  ∃ t, ExecWithin w c s t n ∧ Holds p q k x t ∧ t.regs (Fin.last r) = .inl j

theorem Holds.check (h : Holds p q k x s) {b : ℕ} {yes no : Code M (r+1)} {v : ℕ}
    (ptr : x.regs a = .inl j) (fit : j < 2^w) (lim : b < 2^w)
    (pos : j < b → ∀ t, Holds p q k x t → Computes w p q k x t yes v n)
    (neg : b ≤ j → ∀ t, Holds p q k x t → Computes w p q k x t no v n) :
    Computes w p q k x s (check a b yes no) v (n+3) := by
  have first := exec_word (s := s) (dst := tmp) lim
  have next := h.tmp (.inl b)
  have test := wordLt_eval (len := tmp) fit lim ((next.regs a).trans ptr) (by simp [Data.set])
  by_cases small : j < b
  · obtain ⟨t,⟨_,le,e⟩,out⟩ := pos small _ next
    exact ⟨t,⟨_,by omega,first.seq (.branch_pos (test.trans (by simp [small])) e)⟩,out⟩
  obtain ⟨t,⟨_,le,e⟩,out⟩ := neg (by omega) _ next
  exact ⟨t,⟨_,by omega,first.seq (.branch_neg (test.trans (by simp [small])) e)⟩,out⟩

theorem Holds.copy (h : Holds p q k x s) (ptr : x.regs a = .inl j) (fit : j < 2^w)
    (le : 1 ≤ n) :
    Computes w p q k x s (.op (.copy tmp (low r a))) j n :=
  ⟨_,⟨_,le,exec_copy ((h.regs a).trans ptr) fit⟩,h.tmp _,by simp [Data.set]⟩

end RAMLib.Algebraic.Exchange
