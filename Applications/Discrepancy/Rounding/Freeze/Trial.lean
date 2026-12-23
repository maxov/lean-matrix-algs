import Applications.Discrepancy.Rounding.Freeze.Work

import Applications.Discrepancy.Rounding.Theory.Trajectory

/-! Connect the returned position and sign to the shrinking active
type, with exactly the inherited enumeration used by deletion. -/
namespace MatrixDiscrepancy.Algorithm
open StepCount Near
noncomputable section

variable {δ γ : Type} [Fintype δ] [DecidableEq δ] {goal : γ → Prop}
    {p b n d r k : ℕ} {y : State δ goal p b}

def freezeAt (y : State δ goal p b) (k : ℕ) : ℕ × ℚ := by
  classical
  exact if hn : y.Near k then
    let i := y.firstNear hn
    ((y.enum.symm i).val,if 0 ≤ y.x i then 1 else -1)
  else (Fintype.card y.I,0)

theorem freezeAt_eq (hn : y.Near k) :
    (freezeAt y k).1 = (y.enum.symm (y.firstNear hn)).val ∧
      ((freezeAt y k).2:ℝ) = y.snapSign (y.firstNear hn) := by
  simp [freezeAt,hn,State.snapSign,apply_ite Rat.cast]

theorem ordered_find (k : ℕ) (x : Fin (Fintype.card y.I) → ℚ)
    (coords : ∀ i, (x i : ℝ) = y.x (y.enum i)) :
    Near.find k (List.ofFn x) = freezeAt y k := by
  have good (i) : 1 < |x i|+Motion.dt k ↔ 1 < |y.x (y.enum i)|+step k := by
    rw [← Rat.cast_lt (K := ℝ)]
    simp [Motion.dt,step,coords]
  unfold freezeAt
  split
  · rename_i hn
    let i := y.enum.symm (y.firstNear hn)
    have yes : 1 < |x i|+Motion.dt k := (good i).mpr (by
      simpa [i] using y.firstNear_valid hn)
    have signEq : sign (x i) = if 0 ≤ y.x (y.firstNear hn) then 1 else -1 := by
      have eq := coords i
      rw [show y.enum i = y.firstNear hn from y.enum.apply_symm_apply _] at eq
      simp [sign,← eq]
    dsimp only
    rw [← signEq]
    refine earliest (by simp [i]) yes ?_
    intro j z lt hz
    let t : Fin (Fintype.card y.I) := ⟨j,lt.trans i.isLt⟩
    have eq : x t = z := Option.some.inj ((show (List.ofFn x)[j]? = some (x t) by
      rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact t.isLt),List.getElem_ofFn]).symm.trans hz)
    subst z
    apply le_of_not_gt
    intro bad
    have h := y.firstNear_min hn (y.enum t) ((good t).mp bad)
    rw [Equiv.symm_apply_apply] at h
    exact (not_lt.mpr h) lt
  · rename_i no
    rw [absent, List.length_ofFn]
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact le_of_not_gt fun h => no ⟨_,(good i).mp h⟩

open Cslib.GenericRAM in
def Freezes (y : State δ goal p b) (k : ℕ) : Prop :=
    ∃ x : Fin (Fintype.card y.I) → ℚ, (∀ i, (x i:ℝ) = y.x (y.enum i)) ∧
    ∀ w, Cslib.WordRAM.logWidth 7 (k+2+Fintype.card y.I) ≤ w →
      ∃ t, ExecutesSlice w (Near.program.program 0)
        (.initList (.inl 0) (Near.input.encode (k,List.ofFn x)))
        (Near.output.encode (freezeAt y k)) t ∧ t ≤ 22+4*k+13*Fintype.card y.I

theorem Input.freeze_call (a : Input n d r) (pick : a.Choose) {y : a.Space}
    (hy : Visited (a.searcher pick) (limit n d) a.initial y) (k : ℕ) :
    Freezes y k := by
  choose x hx using fun i => ((a.visited_rational pick hy).coords (y.enum i)).1
  refine ⟨x,hx,fun w hw => ?_⟩
  obtain ⟨t,go,ht⟩ := Near.execute k (List.ofFn x) (w := w) (by simpa [extent] using hw)
  rw [ordered_find k x hx] at go
  have le := inspected_le k (List.ofFn x)
  rw [List.length_ofFn] at le
  exact ⟨_,go,by omega⟩

end
end MatrixDiscrepancy.Algorithm
