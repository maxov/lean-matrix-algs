import RealRAM.Complexity
import MatrixAlgorithms.Types
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul

/-! Reusable streaming kernels. The frame is relative to the incoming
memory, so addresses, weights and scratch contents need no global defaults. -/
namespace RealRAM
noncomputable section
variable {depth : ℕ} {ext : Bool}
open Finset
export MatrixAlgorithms (Vec)

/-- Only real bank b may change. -/
structure ScalarFrame (b : BankId) (s t : Memory) : Prop where
  nat : t.nat = s.nat
  scalar : ∀ a, a ≠ b → t.scalar a = s.scalar a

variable {b a : BankId} {s t u : Memory} {n m : ℕ}

theorem ScalarFrame.refl (b : BankId) (s : Memory) : ScalarFrame b s s := ⟨rfl, fun _ _ => rfl⟩

theorem ScalarFrame.trans (h : ScalarFrame b s t) (g : ScalarFrame b t u) : ScalarFrame b s u :=
  ⟨g.nat.trans h.nat, fun i hi => (g.scalar i hi).trans (h.scalar i hi)⟩

theorem ScalarFrame.write (h : ScalarFrame b s t) (i : ℕ) (x : ℝ) : ScalarFrame b s (t.write b i x) :=
  ⟨h.nat, fun j hj => by simp [Memory.write, hj, h.scalar j hj]⟩

@[simp] theorem read_write (s : Memory) (b : BankId) (i j : ℕ) (x : ℝ) :
    (s.write b i x).scalar b j = if j = i then x else s.scalar b j := by
  simp [Memory.write, Function.update_apply]

def Holds (b : BankId) (x : Vec n) : Assertion := fun s => ∀ i : Fin n, s.scalar b i = x i

theorem ScalarFrame.keep (h : ScalarFrame b s t) (hab : a ≠ b) {x : Vec n} (hx : Holds a x s) :
    Holds a x t := fun i => by rw [h.scalar a hab, hx i]

theorem Holds.unique : Unambiguous (Holds (n := n) b) :=
  fun _ _ _ hx hy => funext fun i => (hx i).symm.trans (hy i)

/-- Thread a state-relative specification into a larger derivation. -/
theorem liftHoare {p : Code ext depth} {P Q : Assertion} {T : ℕ} {e : Env depth}
    (h : ∀ s, P s → Hoare p (· = s) Q T e) : Hoare p P Q T e :=
  fun s hs => h s hs s rfl

def idx {d : ℕ} : NatExpr (d+1) true := .index 0
def header {d : ℕ} (i : ℕ) : NatExpr d true := NatExpr.load 0 (.lit i)
def tabulate (count : NatExpr depth ext) (b : BankId) (x : ScalarExpr (depth+1) ext) := Code.forRange count (.store b (.index 0) x)

def tabCost (count : NatExpr depth ext) (n : ℕ) (x : ScalarExpr (depth+1) ext) :=
  count.cost + 1 + n * (1 + x.cost + 1 + 2)

/-- Overwrite a prefix. The current cell still has its original value,
so pointwise operations may safely alias the destination. -/
theorem tabulate_spec (e : Env depth) (s : Memory) (count : NatExpr depth ext) (b : BankId) (x : ScalarExpr (depth+1) ext) (v : Vec n)
    (size : count.read e s = n)
    (read : ∀ (i : Fin n) t, ScalarFrame b s t → t.scalar b i = s.scalar b i →
      x.read (RealRAM.push i.val e) t = v i) :
    Hoare (tabulate count b x) (· = s) (fun t => ScalarFrame b s t ∧ Holds b v t)
      (tabCost count n x) e := by
  let I : ℕ → Assertion := fun k t => ScalarFrame b s t ∧
    ∀ j : Fin n, t.scalar b j = if j.val < k then v j else s.scalar b j
  have loop : Hoare (tabulate count b x) (· = s) (I n) (tabCost count n x) e := by
    apply Hoare.loop_const count n I (1 + x.cost + 1)
    · rintro _ rfl
      exact ⟨size, ScalarFrame.refl _ _, fun j => by simp⟩
    intro k hk t ht
    let i : Fin n := ⟨k, hk⟩
    have hx := read i t ht.1 (by simpa [i] using ht.2 i)
    change x.read (RealRAM.push k e) t = v i at hx
    refine ⟨?_, le_rfl⟩
    change I (k+1) (t.write b k (x.read (RealRAM.push k e) t))
    rw [hx]
    refine ⟨ht.1.write _ _, ?_⟩
    intro j
    rw [read_write, ht.2 j]
    by_cases hj : j.val = k
    · have : j = i := Fin.ext hj
      subst j
      simp [i]
    · have : j.val < k + 1 ↔ j.val < k := by omega
      simp [hj, this]
  apply loop.weaken (fun _ => id) _ le_rfl
  intro t ht
  exact ⟨ht.1, fun j => by simpa [j.isLt] using ht.2 j⟩

def scatter (count : NatExpr depth ext) (b : BankId) (dest : NatExpr (depth+1) ext) (x : ScalarExpr (depth+1) ext) :=
  Code.forRange count (.store b dest (.add (.load b dest) x))

def scatterCost (count : NatExpr depth ext) (m : ℕ) (dest : NatExpr (depth+1) ext) (x : ScalarExpr (depth+1) ext) :=
  count.cost + 1 + m * (dest.cost + (dest.cost + 1 + x.cost + 1) + 1 + 2)

/-- Add m contributions to arbitrary cells. Repeated destinations sum,
including in the presence of duplicate edges. Address evaluation is paid twice. -/
theorem scatter_spec (e : Env depth) (s : Memory) (count : NatExpr depth ext) (b : BankId)
    (dest : NatExpr (depth+1) ext) (x : ScalarExpr (depth+1) ext) (d : Fin m → Fin n) (w : Vec m) (v : Vec n)
    (size : count.read e s = m) (start : Holds b v s)
    (read : ∀ (i : Fin m) t, ScalarFrame b s t →
      dest.read (RealRAM.push i.val e) t = (d i).val ∧ x.read (RealRAM.push i.val e) t = w i) :
    Hoare (scatter count b dest x) (· = s)
      (fun t => ScalarFrame b s t ∧ Holds b
        (fun j => v j + ∑ i, if j = d i then w i else 0) t)
      (scatterCost count m dest x) e := by
  let term := fun (j : Fin n) (k : ℕ) =>
    if h : k < m then (if j = d ⟨k,h⟩ then w ⟨k,h⟩ else 0) else 0
  let I : ℕ → Assertion := fun k t => ScalarFrame b s t ∧
    ∀ j : Fin n, t.scalar b j = v j + ∑ i ∈ range k, term j i
  have loop : Hoare (scatter count b dest x) (· = s) (I m) (scatterCost count m dest x) e := by
    apply Hoare.loop_const count m I (dest.cost + (dest.cost + 1 + x.cost + 1) + 1)
    · rintro _ rfl
      exact ⟨size, ScalarFrame.refl _ _, fun j => by simpa using start j⟩
    intro k hk t ht
    let i : Fin m := ⟨k, hk⟩
    obtain ⟨hd, hx⟩ := read i t ht.1
    refine ⟨?_, le_rfl⟩
    change I (k+1) (t.write b (dest.read (RealRAM.push i.val e) t)
      (t.scalar b (dest.read (RealRAM.push i.val e) t) + x.read (RealRAM.push i.val e) t))
    rw [hd, hx]
    refine ⟨ht.1.write _ _, ?_⟩
    intro j
    rw [read_write, sum_range_succ, ← add_assoc]
    by_cases hj : j = d i
    · subst j
      simp [term, hk, i, ht.2]
    · have ne : j.val ≠ (d i).val := fun h => hj (Fin.ext h)
      simp only [ne, ite_false, ht.2, term, dite_eq_left hk]
      simp [show j ≠ d ⟨k, hk⟩ from hj]
  apply loop.weaken (fun _ => id) _ le_rfl
  intro t ht
  refine ⟨ht.1, fun j => ?_⟩
  rw [ht.2 j, Finset.sum_range]
  simp [term]

end
end RealRAM
