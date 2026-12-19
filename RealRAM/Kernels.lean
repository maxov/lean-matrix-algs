import RealRAM.Complexity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul

/-! Reusable streaming kernels. The frame is relative to the incoming
memory, so addresses, weights and scratch contents need no global defaults. -/
namespace RealRAM
noncomputable section
open Finset
abbrev Vec (n : ℕ) := Fin n → ℝ

/-- Only real bank b may change. -/
structure Frame (b : Bank) (s t : Mem) : Prop where
  nat : t.nat = s.nat
  real : ∀ a, a ≠ b → t.real a = s.real a

variable {b a : Bank} {s t u : Mem} {n m : ℕ}

theorem Frame.refl (b : Bank) (s : Mem) : Frame b s s := ⟨rfl, fun _ _ => rfl⟩

theorem Frame.trans (h : Frame b s t) (g : Frame b t u) : Frame b s u :=
  ⟨g.nat.trans h.nat, fun i hi => (g.real i hi).trans (h.real i hi)⟩

theorem Frame.write (h : Frame b s t) (i : ℕ) (x : ℝ) : Frame b s (t.write b i x) :=
  ⟨h.nat, fun j hj => by simp [Mem.write, hj, h.real j hj]⟩

@[simp] theorem read_write (s : Mem) (b : Bank) (i j : ℕ) (x : ℝ) :
    (s.write b i x).real b j = if j = i then x else s.real b j := by
  simp [Mem.write, Function.update_apply]

def Holds (b : Bank) (x : Vec n) : Assertion := fun s => ∀ i : Fin n, s.real b i = x i

theorem Frame.keep (h : Frame b s t) (hab : a ≠ b) {x : Vec n} (hx : Holds a x s) :
    Holds a x t := fun i => by rw [h.real a hab, hx i]

theorem Holds.unique : Unambiguous (Holds (n := n) b) :=
  fun _ _ _ hx hy => funext fun i => (hx i).symm.trans (hy i)

/-- Thread a state-relative specification into a larger derivation. -/
theorem liftTriple {p : Cmd} {P Q : Assertion} {T : ℕ} {e : Env}
    (h : ∀ s, P s → Triple p (· = s) Q T e) : Triple p P Q T e :=
  fun s hs => h s hs s rfl

def idx := Addr.index 0
def header (i : ℕ) := Addr.load 0 (.lit i)
def tabulate (count : Addr) (b : Bank) (x : Expr) := Cmd.loop count (.store b idx x)

def tabCost (count : Addr) (n : ℕ) (x : Expr) :=
  count.cost + 1 + n * (1 + x.cost + 1 + 2)

/-- Overwrite a prefix. The current cell still has its original value,
so pointwise operations may safely alias the destination. -/
theorem tabulate_spec (e : Env) (s : Mem) (count : Addr) (b : Bank) (x : Expr) (v : Vec n)
    (size : count.eval e s = n)
    (read : ∀ (i : Fin n) t, Frame b s t → t.real b i = s.real b i →
      x.eval (i.val :: e) t = v i) :
    Triple (tabulate count b x) (· = s) (fun t => Frame b s t ∧ Holds b v t)
      (tabCost count n x) e := by
  let I : ℕ → Assertion := fun k t => Frame b s t ∧
    ∀ j : Fin n, t.real b j = if j.val < k then v j else s.real b j
  have loop : Triple (tabulate count b x) (· = s) (I n) (tabCost count n x) e := by
    apply Triple.loop_const count n I (1 + x.cost + 1)
    · rintro _ rfl
      exact ⟨size, Frame.refl _ _, fun j => by simp⟩
    intro k hk t ht
    let i : Fin n := ⟨k, hk⟩
    have hx := read i t ht.1 (by simpa [i] using ht.2 i)
    change x.eval (k :: e) t = v i at hx
    refine ⟨?_, le_rfl⟩
    change I (k+1) (t.write b k (x.eval (k :: e) t))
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

def scatter (count : Addr) (b : Bank) (dest : Addr) (x : Expr) :=
  Cmd.loop count (.store b dest (.add (.load b dest) x))

def scatterCost (count : Addr) (m : ℕ) (dest : Addr) (x : Expr) :=
  count.cost + 1 + m * (dest.cost + (dest.cost + 1 + x.cost + 1) + 1 + 2)

/-- Add m contributions to arbitrary cells. Repeated destinations sum,
including in the presence of duplicate edges. Address evaluation is paid twice. -/
theorem scatter_spec (e : Env) (s : Mem) (count : Addr) (b : Bank)
    (dest : Addr) (x : Expr) (d : Fin m → Fin n) (w : Vec m) (v : Vec n)
    (size : count.eval e s = m) (start : Holds b v s)
    (read : ∀ (i : Fin m) t, Frame b s t →
      dest.eval (i.val :: e) t = (d i).val ∧ x.eval (i.val :: e) t = w i) :
    Triple (scatter count b dest x) (· = s)
      (fun t => Frame b s t ∧ Holds b
        (fun j => v j + ∑ i, if j = d i then w i else 0) t)
      (scatterCost count m dest x) e := by
  let term := fun (j : Fin n) (k : ℕ) =>
    if h : k < m then (if j = d ⟨k,h⟩ then w ⟨k,h⟩ else 0) else 0
  let I : ℕ → Assertion := fun k t => Frame b s t ∧
    ∀ j : Fin n, t.real b j = v j + ∑ i ∈ range k, term j i
  have loop : Triple (scatter count b dest x) (· = s) (I m) (scatterCost count m dest x) e := by
    apply Triple.loop_const count m I (dest.cost + (dest.cost + 1 + x.cost + 1) + 1)
    · rintro _ rfl
      exact ⟨size, Frame.refl _ _, fun j => by simpa using start j⟩
    intro k hk t ht
    let i : Fin m := ⟨k, hk⟩
    obtain ⟨hd, hx⟩ := read i t ht.1
    refine ⟨?_, le_rfl⟩
    change I (k+1) (t.write b (dest.eval (i.val :: e) t)
      (t.real b (dest.eval (i.val :: e) t) + x.eval (i.val :: e) t))
    rw [hd, hx]
    refine ⟨ht.1.write _ _, ?_⟩
    intro j
    rw [read_write, sum_range_succ, ← add_assoc]
    by_cases hj : j = d i
    · subst j
      simp [term, hk, i, ht.2]
    · have ne : j.val ≠ (d i).val := fun h => hj (Fin.ext h)
      simp only [ne, if_false, ht.2, term, dif_pos hk]
      simp [show j ≠ d ⟨k, hk⟩ from hj]
  apply loop.weaken (fun _ => id) _ le_rfl
  intro t ht
  refine ⟨ht.1, fun j => ?_⟩
  rw [ht.2 j, Finset.sum_range]
  simp [term]

end
end RealRAM
