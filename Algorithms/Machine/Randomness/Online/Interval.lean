module
public import Algorithms.Machine.Randomness.Online.Contract
import Mathlib.Tactic.Linarith

/-! Compile an interval locator into a variable-length sampler. The first
digit can use a fast index. A linear scan is sufficient on the rare
continuation paths. The postcondition can include the caller's frame. -/
@[expose] public section
namespace RAMLib.Online
open Cslib GenericRAM.Algebraic Flat Random
noncomputable section

variable {r pc H T n : ℕ} {s : Source} {p : Program r} {x y : Data r}
    {v : Score (Exit r)} {β : Type} [Fintype β] {P : Partition β}

theorem Bound.cpu {c : CPU r} {A : ℝ} (place : Placed s p pc (.cpu c))
    (run : GenericRAM.ExecWithin s.width c x y n)
    (b : Bound (step s p) v (pc+c.size,y) H T A) :
    Bound (step s p) v (pc,x) H (n+T) (v.pay n 0+A) := by
  obtain ⟨k,le,h⟩ := run
  exact (Bound.chain (place.cpu h) b).mono le_rfl (by omega) (add_le_add (v.pay_mono le le_rfl) le_rfl)

structure Locator (r : ℕ) where
  dst : Fin r
  first : CPU r
  more : GenericRAM.Cond real r
  refineCell : CPU r

namespace Locator

def body (a : Locator r) : Block r := .seq (.draw a.dst) (.cpu a.refineCell)
def retryLoop (a : Locator r) : Block r := .loop a.more a.body
def sample (a : Locator r) : Block r := .seq (.seq (.draw a.dst) (.cpu a.first)) a.retryLoop

structure Spec (a : Locator r) (s : Source) (P : Partition β) (x : Data r)
    (work : β → ℕ) (cost : ℕ) (out : β → Data r → Prop) where
  ready : {d : ℕ} → Fin d → Data r → Prop
  start : ∀ j : s.Digit, ∃ y,
    GenericRAM.ExecWithin s.width a.first (x.set a.dst (.inl j.val)) y
      ((P.certify j).elim cost work) ∧
    (P.certify j).elim (ready j y) (fun i => out i y)
  refineCell : ∀ {d} (j : Fin d) (y : Data r), ready j y → ∀ b : s.Digit, ∃ z,
    GenericRAM.ExecWithin s.width a.refineCell (y.set a.dst (.inl b.val)) z cost ∧
    (P.certify (extend j b)).elim (ready (extend j b) z) (fun i => out i z)
  enter : ∀ {d} {j : Fin d} {y}, ready j y → a.more.eval s.width y = some true
  exit : ∀ {i y}, out i y → a.more.eval s.width y = some false

variable {a : Locator r} {work : β → ℕ} {cost : ℕ} {out : β → Data r → Prop}
  (h : a.Spec s P x work cost out) {f : β → ℝ}

def fee (s : Source) (v : Score (Exit r)) (cost : ℕ) := v.pay (s.cost+1+(cost+3)) 1
def price (v : Score (Exit r)) (work : β → ℕ) (f : β → ℝ) (i : β) :=
  v.pay (work i+2) 0 + f i

include h in
private theorem continuation (loop : Placed s p pc a.retryLoop) (slow : v.deadline = false)
    (done : ∀ i y, out i y → Bound (step s p) v (pc+a.retryLoop.size,y) H (T-(work i+2)) (f i))
    {d : ℕ} (j : Fin d) (hy : h.ready j y) (miss : P.certify j = none) :
    Bound (step s p) v (pc+2,y) H 0
      (P.debt (2^s.bits) (fee s v cost) (price v work f) H j) := by
  let ready : {d : ℕ} → Fin d → State r → Prop :=
    fun j z => z.1 = pc+2 ∧ h.ready j z.2
  apply Bound.retry slow ready _ j ⟨rfl,hy⟩ miss
  intro K D hk u z hz _
  obtain ⟨i,z⟩ := z
  obtain ⟨rfl,hz⟩ : i = pc+2 ∧ h.ready u z := hz
  refine ⟨_,loop.body.left.request,fun b recur => ?_⟩
  obtain ⟨w,run,res⟩ := h.refineCell u z hz b
  have back := loop.back (x := w)
  rw [show pc+2+a.body.size = pc+2+1+a.refineCell.size by simp [body,Block.size]; omega] at back
  have pay : fee s v cost - v.pay (s.cost+1) 1 = v.pay (cost+3) 0 := by
    unfold fee
    rw [show v.pay (s.cost+1+(cost+3)) 1 = _ from v.pay_add (s.cost+1) 1 (cost+3) 0]
    ring
  rw [pay,Partition.value]
  cases e : P.certify (extend u b) with
  | none =>
    rw [e] at res
    have hr := recur (pc+2,w) ⟨rfl,res⟩ e
    have bnd := Bound.cpu loop.body.right run
      (Bound.next back (Bound.next (loop.enter (h.enter res)) hr))
    refine (bnd.relax slow).mono le_rfl le_rfl ?_
    rw [← add_assoc (v.pay 1 0),← add_assoc,← Score.pay_add,← Score.pay_add]
    exact add_le_add (v.pay_mono (by omega) le_rfl) le_rfl
  | some i =>
    rw [e] at res
    have hr := (done i w res).mono hk.le le_rfl le_rfl
    have bnd := Bound.cpu loop.body.right run
      (Bound.next back (Bound.chain (loop.exit (h.exit res)) hr))
    refine (bnd.relax slow).mono le_rfl le_rfl ?_
    unfold price
    rw [← add_assoc (v.pay 1 0),← add_assoc,← Score.pay_add,← Score.pay_add]
    exact add_le_add le_rfl (le_add_of_nonneg_left (v.pay_nn ..))


def overhead (s : Source) (v : Score (Exit r)) (d cost : ℕ) :=
  v.pay (s.cost+1) 1 + fee s v cost * (d * (4/(↑(2^s.bits:ℕ):ℝ))) +
    (v.pay (cost+1) 0 + v.risk) * (d * (2/(↑(2^s.bits:ℕ):ℝ)))

include h in
/-- Allow the remaining deadline to depend on the selected bin. If even
the fast lookup exceeds the available clock, its outcome must cover the
unit timeout penalty. -/
theorem apply (place : Placed s p pc a.sample) (wide : 1 < 2^s.bits)
    (nn : ∀ i, 0 ≤ f i)
    (short : v.deadline = true → ∀ i, T < work i+2 → 1 ≤ f i)
    (done : ∀ i y, out i y → Bound (step s p) v (pc+a.sample.size,y) H (T-(work i+2)) (f i)) :
    Bound (step s p) v (pc,x) H (s.cost+1+T)
      (P.payoff (price v work f) + overhead s v (Fintype.card β) cost) := by
  let m := pc+1+a.first.size
  have loop : Placed s p m a.retryLoop := by
    simpa only [m,← add_assoc,Block.size] using place.right
  rw [show pc+a.sample.size = m+a.retryLoop.size by simp [m,sample,Block.size,add_assoc]] at done
  have pos (i) : 0 ≤ price v work f i := add_nonneg (v.pay_nn ..) (nn i)
  have nf : 0 ≤ fee s v cost := v.pay_nn ..
  have ne := add_nonneg (v.pay_nn (cost+1) 0) v.risk_nn
  unfold overhead
  rw [show P.payoff (price v work f) + _ =
    v.pay (s.cost+1) 1 + (P.payoff (price v work f) +
      Partition.reserve β (fee s v cost) (2^s.bits) +
        (v.pay (cost+1) 0 + v.risk) * (Fintype.card β * (2/(↑(2^s.bits:ℕ):ℝ)))) by
    unfold Partition.reserve; ring]
  apply Bound.sample place.left.left.request wide pos nf ne
  · intro j i e
    obtain ⟨y,run,ok⟩ := h.start j
    rw [e] at run ok
    simp only [Option.elim_some] at run ok
    by_cases late : v.deadline = true ∧ T < work i+2
    · exact (Bound.late late.1).mono le_rfl le_rfl
        ((short late.1 i late.2).trans (le_add_of_nonneg_left (v.pay_nn ..)))
    have b := Bound.cpu place.left.right run (Bound.chain (loop.exit (h.exit ok)) (done i y ok))
    rw [← add_assoc (v.pay (work i) 0),← Score.pay_add] at b
    by_cases enough : work i+2 ≤ T
    · exact b.mono (by omega) (by omega) le_rfl
    exact (b.relax (Bool.eq_false_iff.mpr (fun e => late ⟨e,by omega⟩))).mono (by omega) le_rfl le_rfl
  · intro j e
    obtain ⟨y,run,ok⟩ := h.start j
    rw [e] at run ok
    simp only [Option.elim_none] at run ok
    by_cases late : v.deadline = true
    · apply (Bound.late late).mono le_rfl le_rfl
      have debt := P.debt_nonneg (R := 2^s.bits) nf pos (H-1) j
      rw [Score.risk,ite_eq_left late]
      exact (le_add_of_nonneg_left (v.pay_nn ..)).trans (le_add_of_nonneg_right debt)
    have slow := Bool.eq_false_iff.mpr late
    have rest := continuation h (H := H-1) (T := T) loop slow
      (fun i y hy => (done i y hy).mono (by omega) le_rfl le_rfl) j ok e
    have b := Bound.cpu place.left.right run (Bound.next (loop.enter (h.enter ok)) rest)
    refine (b.relax slow).mono le_rfl le_rfl ?_
    rw [← add_assoc,← Score.pay_add]
    exact add_le_add (le_add_of_nonneg_right v.risk_nn) le_rfl

end Locator
end
end RAMLib.Online
