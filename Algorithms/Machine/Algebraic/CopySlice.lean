module
public import Algorithms.Machine.Algebraic.Transfer

/-! Copy encoded data, including records mixing words and field entries. -/
public section
namespace RAMLib.Algebraic.Tabulate
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
  {r n p q w : ℕ} {s : Data (model K less) r} {xs : List (ℕ ⊕ K)} {src : Fin r}

theorem copySlice (u : Tabulate r) (P : Fin r → Prop)
    (spare : ∀ j, P j → j ≠ u.idx ∧ j ≠ u.tmp ∧ j ≠ u.val)
    (fixed : P u.one ∧ P u.len ∧ P u.dst) (live : P src) (ne : u.idx ≠ u.val)
    (one : s.regs u.one = .inl 1) (len : s.regs u.len = .inl n)
    (dest : s.regs u.dst = .inl p) (source : s.regs src = .inl q)
    (fit : n < 2^w) (hp : p+n ≤ 2^w) (hq : q+n ≤ 2^w) (safe : q+n ≤ p ∨ p ≤ q)
    (size : xs.length = n) (cells : OutputsSlice s.mem q xs)
    (valid : ∀ v ∈ xs, admissible w v = true) :
    ∃ t, Exec w (u.copy src) s t (1+(n*7+2)) ∧
      WritesIn w (u.copy src) s (Set.Ico p (p+n)) ∧ OutputsSlice t.mem p xs ∧
      (∀ i, P i → t.regs i = s.regs i) ∧ (∀ a, a < p ∨ p+n ≤ a → t.mem a = s.mem a) := by
  subst n
  obtain ⟨t,run,wr,out,regs,rest⟩ := u.copy_spec P (z := xs.get) spare fixed live ne
    one len dest source fit hp hq safe (fun i => cells _ i.isLt)
    (fun i => valid _ (List.get_mem ..))
  exact ⟨t,run,wr,fun i hi => out ⟨i,hi⟩,regs,rest⟩

end RAMLib.Algebraic.Tabulate
