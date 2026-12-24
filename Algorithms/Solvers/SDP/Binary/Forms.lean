import Algorithms.Solvers.SDP.Binary.Find
import Algorithms.Solvers.SDP.Theory.Solve

/-! Tabulate an affine expression one coefficient at a time. Slot zero
is the constant. The remaining slots are the coefficients in order. -/
namespace MatrixAlgorithms.SDP.Binary
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM MatrixAlgorithms.Rational.Binary
open scoped RatTable

variable {d n : ℕ}

def slot (f : Form d) (k : Fin (d+1)) : ℚ := Fin.cons (α := fun _ => ℚ) f.1 f.2 k

@[simp] theorem slot_const (a : ℚ) (k : Fin (d+1)) :
    slot (Form.const a) k = if k.val = 0 then a else 0 := by
  cases k using Fin.cases <;> simp [slot, Form.const]

@[simp] theorem slot_coord (i : Fin d) (k : Fin (d+1)) :
    slot (Form.coord i) k = if k.val = i.val+1 then 1 else 0 := by
  cases k using Fin.cases <;> simp [slot,Form.coord,Pi.single_apply,Fin.val_inj]

@[simp] theorem slot_add (a b : Form d) (k) : slot (a+b) k = slot a k + slot b k := by
  cases k using Fin.cases <;> simp [slot]

@[simp] theorem slot_sub (a b : Form d) (k) : slot (a-b) k = slot a k - slot b k := by
  cases k using Fin.cases <;> simp [slot]

@[simp] theorem slot_smul (r : ℚ) (a : Form d) (k) : slot (r • a) k = r * slot a k := by
  cases k using Fin.cases <;> simp [slot]

@[simp] theorem slot_sum (f : Fin n → Form d) (k) :
    slot (∑ i, f i) k = ∑ i, slot (f i) k := by
  cases k using Fin.cases <;> simp [slot,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply]

def tab (d n : ℕ) (f : ℕ → ℕ → ℕ → ℚ) : Data :=
  (RowTable.tabulate n n (f 0),
    (List.range d).map (fun k => RowTable.tabulate n n (f (k+1))))

def scalar (d : ℕ) (f : ℕ → ℚ) := tab d 1 (fun k _ _ => f k)

theorem tab_eq (f : ℕ → ℕ → ℕ → ℚ) (A : Fin n → Fin n → Form d) (sym)
    (hf : ∀ k i j, f k.val i.val j.val = slot (A i j) k) :
    tab d n f = block (Form.block A sym) := by
  unfold tab block pack
  rw [List.map_range_eq_ofFn]
  refine Prod.ext (tabulate_ofMatrix _ _ (fun i j => by simpa [slot,Form.block] using hf 0 i j)) ?_
  exact congrArg List.ofFn (funext fun k =>
    tabulate_ofMatrix _ _ (fun i j => by simpa [slot,Form.block] using hf k.succ i j))

theorem scalar_eq (f : ℕ → ℚ) (a : Form d) (hf : ∀ k, f k.val = slot a k) :
    scalar d f = block (Form.ge a) := tab_eq _ _ _ (fun k _ _ => hf k)

def sumQ (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum

theorem sumQ_eq (n) (f : ℕ → ℚ) : sumQ n f = ∑ i : Fin n, f i.val := by
  rw [sumQ,List.map_range_eq_ofFn,List.sum_ofFn]

end MatrixAlgorithms.SDP.Binary
