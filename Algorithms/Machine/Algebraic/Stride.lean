module
public import Algorithms.Machine.Algebraic.Seek
import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.Sqrt

/-! Probe a monotone array with successively larger strides. After a
successful probe or an overshoot, finish in the bracket with Linear.seek.
The time is both linear in the distance and O(√n), with no square root
computation on the machine. -/
@[expose] public section
namespace RAMLib.Algebraic.Stride
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

variable {n w p lo i : ℕ} {s : Data real 24} {v : Fin n → ℝ} {x : ℝ}

def jump : Code real 24 :=
  (.seq (.op (.alu .wordAdd 8 ![10,1])) (.seq (.op (.alu .wordAdd 11 ![11,1])) (.op (.alu .wordAdd 10 ![8,11]))))

def advance : Code real 24 :=
  .seq (loadAt 12 12 6 10)
    (.branch (.test .lt ![13,12]) (.op (.copy 10 2))
      jump)

def probe : Code real 24 := .loop (belowLength 10 2) advance

def seek : Code real 24 :=
  .seq (.op (.copy 11 1)) <| .seq (.op (.alu .wordAdd 10 ![8,1])) <| .seq probe Linear.seek

def cap (n : ℕ) := 6 * (n.sqrt + 1)

private theorem walk {b k : ℕ} (one : s.regs 1 = .inl 1) (len : s.regs 2 = .inl n)
    (ptr : s.regs 6 = .inl p) (keys : ∀ j : Fin n, s.mem (p+j.val) = .inr (v j))
    (target : s.regs 13 = .inr x) (left : s.regs 8 = .inl lo)
    (atProbe : s.regs 10 = .inl (lo+(k+1))) (stride : s.regs 11 = .inl (k+1))
    (fit : p+4*n+3 < 2^w) (top : i < n) (le : lo ≤ i)
    (start : b + 2*k ≤ lo) (square : k*k ≤ 2*lo)
    (order : ∀ j : Fin n, x < v j ↔ i ≤ j.val) (fuel : ℕ) (room : i-lo ≤ fuel) :
    ∃ t c l, ExecWithin w probe s t c ∧ t.regs 8 = .inl l ∧ l ≤ i ∧
      c + 7*(i-l) + 10*k ≤ 7*min (i-b) (cap n) + 10 := by
  induction fuel using Nat.strong_induction_on generalizing s lo k with
  | ind fuel ih =>
    have small : k ≤ 2*n.sqrt+1 := by
      have h := Nat.lt_succ_sqrt n
      by_contra! bad
      nlinarith [Nat.mul_self_le_mul_self bad]
    have lim : k ≤ n := by omega
    let u := lo+(k+1)
    have fitU : u < 2^w := by unfold u; omega
    have cmp := wordLt_eval fitU (by omega : n < 2^w) atProbe len
    have endCost (h : i ≤ u) : 10 + 7*(i-lo) + 10*k ≤ 7*min (i-b) (cap n) + 10 := by
      unfold u at h
      unfold cap
      omega
    by_cases inside : u < n
    case neg =>
      exact ⟨s,2,lo,.loop_exit (cmp.trans (by simp [inside])),left,le,
        by have := endCost (by omega); omega⟩
    let j : Fin n := ⟨u,inside⟩
    let d := s.set 12 (.inr (v j))
    have get : Exec w (loadAt 12 12 6 10) s d 2 := by
      simpa [d,Data.set] using exec_loadFieldAt (dst := 12) (tmp := 12) ptr atProbe
        (by omega : p+u < 2^w) (keys j)
    have test := lt_eval (s := d) (a := 13) (b := 12) (x := x) (y := v j) w target rfl
    have iff : x < v j ↔ i ≤ u := order j
    by_cases reached : i ≤ u
    · have cp := exec_copy (s := d) (dst := 10) (a := 2) (n := n) len (by omega : n < 2^w)
      have step : ExecWithin w advance s (d.set 10 (.inl n)) 5 :=
        get.within.seq (.branch_pos (test.trans (by simp [iff,reached]))
          (cp.within.mono (by decide : 1 ≤ 2)))
      have stop := wordLt_eval (s := d.set 10 (.inl n)) (idx := 10) (len := 2)
        (by omega : n < 2^w) (by omega : n < 2^w) rfl len
      exact ⟨_,5+2+2,lo,.loop_iter (cmp.trans (by simp [inside])) step
        (.loop_exit (stop.trans (by simp))),left,le,by have := endCost reached; omega⟩
    have far : lo + (k+1) < i := Nat.lt_of_not_ge reached
    let e := ((d.set 8 (.inl (u+1))).set 11 (.inl (k+1+1))).set 10 (.inl (u+1+(k+1+1)))
    have jump : Exec w jump d e 3 :=
      thenDo 2 (exec_wordAdd (dst := 8) (a := 10) (b := 1) (u := u) (v := 1)
        atProbe one (by omega)) <|
      thenDo 1 (exec_wordAdd (dst := 11) (a := 11) (b := 1) (u := k+1) (v := 1)
        (by exact stride) (by exact one) (by omega))
        (exec_wordAdd (a := 8) (b := 11) (u := u+1) (v := k+1+1) rfl rfl (by omega))
    have step : ExecWithin w advance s e 7 :=
      get.within.seq (.branch_neg (test.trans (by simp [iff,reached])) jump.within)
    have sq : (k+1)*(k+1) ≤ 2*(u+1) := by unfold u; nlinarith
    obtain ⟨t,c,l,tail,out,ok,pay⟩ := ih (i-(u+1)) (by unfold u; omega) (s := e) (lo := u+1) (k := k+1)
      one len ptr keys target rfl rfl rfl (by omega) (by unfold u; omega) sq (by unfold u; omega)
    exact ⟨_,7+c+2,l,.loop_iter (cmp.trans (by simp [inside])) step tail,out,ok,by omega⟩

theorem seek_spec (one : s.regs 1 = .inl 1) (len : s.regs 2 = .inl n)
    (ptr : s.regs 6 = .inl p) (keys : ∀ j : Fin n, s.mem (p+j.val) = .inr (v j))
    (target : s.regs 13 = .inr x) (left : s.regs 8 = .inl lo)
    (fit : p+4*n+3 < 2^w) (le : lo ≤ i) (top : i < n)
    (order : ∀ j : Fin n, x < v j ↔ i ≤ j.val) :
    ∃ t, ExecWithin w seek s t (7*min (i-lo) (cap n)+22) ∧ t.regs 8 = .inl i := by
  let a := (s.set 11 (.inl 1)).set 10 (.inl (lo+1))
  obtain ⟨t,c,l,run,out,ok,pay⟩ := walk (s := a) (k := 0) (b := lo)
    one len ptr keys target left rfl rfl fit top le (by omega) (by simp) order _ le_rfl
  have f := Frame.scratch run {8,10,11,12} (by decide)
  obtain ⟨d,tail,result,_⟩ := Linear.seek_spec ((f.reg 1 (by decide)).trans one)
    ((f.reg 2 (by decide)).trans len) ((f.reg 6 (by decide)).trans ptr)
    (fun j => (congrFun f.mem_eq _).trans (keys j)) ((f.reg 13 (by decide)).trans target)
    out (by omega : p+n < 2^w) ok top order
  have init := exec_copy (dst := 11) one (by omega : 1 < 2^w)
  have add := exec_wordAdd (x := s.set 11 (.inl 1)) (a := 8) (b := 1) (dst := 10)
    (u := lo) (v := 1) left one (by omega : lo+1 < 2^w)
  exact ⟨_,(init.within.seq (add.within.seq (run.seq tail))).mono (by omega),result⟩

end
end RAMLib.Algebraic.Stride
