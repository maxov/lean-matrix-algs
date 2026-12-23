import Applications.Discrepancy.Rounding.Motion.Work

import Applications.Discrepancy.Direction.Run

/-! At every visited active state, either orientation of the chosen
direction produces the same coordinates as the analytic trial. -/
namespace MatrixDiscrepancy.Algorithm
open Cslib.GenericRAM StepCount Motion
open Gaussian.Exact.RAM (output)
noncomputable section

variable {n d r k B : ℕ}

def motionTime (k B : ℕ) := 96+4*k+44*(3*k+Nat.clog 2 (B+7))

def Moves (B k : ℕ) (x r h u : ℝ) : Prop :=
  ∃ a : Velocity, a.k = k ∧ (a.x:ℝ) = x ∧ (a.r:ℝ) = r ∧ (a.h:ℝ) = h ∧ (a.u:ℝ) = u ∧
    ∀ w, Cslib.WordRAM.logWidth 8 k ≤ w →
      ∃ (v : ℚ × ℚ) (t : ℕ), ExecutesSlice w (Motion.program.program 0)
        (.initList (.inl 0) (Motion.input.encode a)) (output.encode v) t ∧
        t ≤ motionTime k B ∧ (v.1:ℝ) = x + rnd k (step k*h) ∧
          (v.2:ℝ) = r + rnd k (trialScale r h u (step k)-r)

theorem moves {x r h u : ℝ} (hx : RQ x) (hr : RQ r) (hh : RQ h) (hu : RQ u)
    (lo : 1 ≤ r) (hi : r ≤ B) (vel : |h| ≤ 1 ∧ |u| ≤ 1) :
    Moves B k x r h u := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨r,rfl⟩ := hr
  obtain ⟨h,rfl⟩ := hh
  obtain ⟨u,rfl⟩ := hu
  let a : Velocity := ⟨k,x,r,h,u,by exact_mod_cast lo,by exact_mod_cast vel.1,
    by exact_mod_cast vel.2⟩
  have size : ⌈r⌉₊ ≤ B := Nat.ceil_le.mpr (by exact_mod_cast hi)
  have le : Nat.clog 2 (mag a+1) ≤ Nat.clog 2 (B+7) :=
    Nat.clog_mono_right 2 (by change ⌈r⌉₊+6+1 ≤ B+7; omega)
  refine ⟨a,rfl,rfl,rfl,rfl,rfl,fun w hw => ?_⟩
  obtain ⟨t,run,ht⟩ := Motion.execute a hw
  exact ⟨_,_,run,ht.trans (by unfold height motionTime; change 96+4*k+44*(3*k+_) ≤ _; omega),
    advance a⟩

theorem Input.move_calls (a : Input n d r) {y : a.Space}
    (hy : Visited (a.searcher a.pickColumn) (limit n d) a.initial y)
    (hv : y.pot ≤ (limit n d:ℝ)) (hd : y.done = false) (k : ℕ) (i : y.I) :
    let v := a.pickColumn y hv hd
    Moves (limit n d) k (y.x i) (y.r i) (v.h i) (v.u i) ∧
      Moves (limit n d) k (y.x i) (y.r i) (-v.h i) (-v.u i) := by
  let v := a.pickColumn y hv hd
  obtain ⟨hx,hr⟩ := (a.visited_rational a.pickColumn hy).coords i
  obtain ⟨hh,hu⟩ := (a.directions hy hv hd).2.2.1 i
  have lower := y.feas.scale_lower i
  have pos : (0 : ℝ) < limit n d := by linarith [(parameters n d r).lb]
  have upper := ((y.feas.boundary_bounds pos hv).2 i).1
  have neg {z : ℝ} (h : RQ z) : RQ (-z) := by
    obtain ⟨z,rfl⟩ := h
    exact ⟨-z,Rat.cast_neg z⟩
  exact ⟨moves hx hr hh hu lower upper (v.vel i),moves hx hr (neg hh) (neg hu) lower upper
    (by simpa only [abs_neg] using v.vel i)⟩

end
end MatrixDiscrepancy.Algorithm
