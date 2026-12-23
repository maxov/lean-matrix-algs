module
public import Computation.Random.Online.Quiet
public import Computation.Random.Online.Contract
public import Foundations.Probability.Uniform

/-! Replace the final halt of an online block by a continuation.
The continuation sees the complete exit state. Even if the old clock
expires, the extra risk is bounded by the old timeout charge. -/
@[expose] public section
namespace RAMLib.Online.Flat
open Cslib GenericRAM.Algebraic Random
noncomputable section
variable {r : ℕ} {s : Source} {a : Block r} {p : Program r} {out : Fin r}
    {x : State r} {T H : ℕ} {δ : ℝ}

theorem Block.emit_no_halt (a : Block r) (pc : ℕ) (out : Fin r) :
    Sum.inl (.halt out) ∉ a.emit pc := by
  induction a generalizing pc <;> simp_all [Block.emit,assemble_no_halt]

theorem Placed.before (place : Placed s p 0 a) (lt : x.1 < a.size) :
    step s p x = step s (a.program out) x := by
  obtain ⟨⟨l,r,eq,len⟩,_⟩ := place
  have empty : l = [] := by simpa using len
  subst l
  have same : p[x.1]? = (a.program out)[x.1]? := by
    simp only [Block.program,eq,List.nil_append,List.getElem?_append_left (show x.1 <
      (a.emit 0).length by simpa)]
  simp only [step,GenericRAM.step,List.getElem?_map,same]

theorem Placed.transition (place : Placed s p 0 a) (out : Fin r) (x : State r) :
    let u := step s (a.program out) x
    u = .fault ∨ (x.1 = a.size ∧ real.validMove s.width (x.2.regs out) = true ∧ u = .halt (x.2.regs out,x.2)) ∨
      (step s p x = u ∧ ∀ y, u ≠ .halt y) := by
  dsimp only
  rcases lt_trichotomy x.1 a.size with lt|eq|gt
  · refine .inr (.inr ⟨place.before lt,?_⟩)
    intro y stop
    have get : (a.program out)[x.1]? = some ((a.emit 0)[x.1]'(by simpa)) := by
      rw [Block.program,List.getElem?_append_left (by simpa),List.getElem?_eq_getElem]
    have mem := List.getElem_mem (show x.1 < (a.emit 0).length by simpa)
    cases h : (a.emit 0)[x.1]'(by simpa) with
    | inr j => simp [step,get,h] at stop; split at stop <;> contradiction
    | inl o =>
      rw [h] at mem get
      cases o with
      | halt i => exact a.emit_no_halt 0 i mem
      | _ => simp [step,GenericRAM.step,get,erase,GenericRAM.Outcome.continue] at stop
             split at stop <;> try contradiction
             rename_i bad
             repeat' split at bad
             all_goals contradiction
  · have get : (a.program out)[x.1]? = some (.inl (.halt out)) := by
      rw [Block.program,eq,List.getElem?_append_right (by simp),Block.length,Nat.sub_self]
      rfl
    simp only [step,GenericRAM.step,List.getElem?_map,get,Option.map_some,erase]
    split_ifs <;> simp_all only [real,model,or_true,true_or,and_self,reduceCtorEq]
  have none : (a.program out)[x.1]? = none := List.getElem?_eq_none (by simp [Block.program]; omega)
  simp [step,GenericRAM.step,none]

def failureScore {α : Type} (P : α → Prop) : Score α :=
  Score.timed (fun z => miss (P z)) (by intro z; unfold miss; split <;> simp)

theorem failureScore_cost {α σ : Type} (P : α → Prop) (f : σ → Action s σ α) (t : ℕ) (u : σ) :
    (failureScore P).cost f t u =
      (run f t u).expectReal (fun z => z.result.elim 1 (fun y => miss (P y))) := by
  unfold Score.cost
  congr 1
  funext a
  simp [failureScore,Score.timed,Score.eval,Score.pay]

/-- A successful exit points to the actual return register and can be
moved at the current width. Charge the final halt even on success. -/
theorem Block.finish (a : Block r) (out : Fin r) {P : Exit r → Prop} {z : Exit r}
    (fit : a.size < 2^s.width) (good : P z) (ret : z.1 = z.2.regs out)
    (valid : real.validMove s.width z.1 = true) :
    Bound (step s (a.program out)) (failureScore P) (a.size,z.2) H 1 0 := by
  have stop := a.halt (s := s) (x := z.2) out fit (by rw [← ret]; exact valid)
  refine (Bound.halt (v := failureScore P) stop (le_refl (0:ℝ)) ?_).deadline rfl
  rw [← ret,Prod.mk.eta]
  simp [failureScore,Score.timed,miss,good]

theorem Placed.extend (place : Placed s p 0 a) (out : Fin r)
    (P : Exit r → Prop) {v : Score (Exit r)} (timed : v.deadline = true)
    (nn : 0 ≤ δ) (done : ∀ y, P y → real.validMove s.width y.1 = true → Bound (step s p) v (a.size,y.2) H T δ)
    (t u : ℕ) (enough : t+T ≤ u) (le : u ≤ H) :
    v.cost (step s p) u x ≤ (failureScore P).cost (step s (a.program out)) t x + δ := by
  obtain ⟨cpu,dig,_⟩ := v.limited timed
  have pay (a b) : v.pay a b = 0 := by simp [Score.pay,cpu,dig]
  induction t using Nat.strong_induction_on generalizing x u with
  | ind t ih =>
    have small := (v.small (step := step s p) timed u x).trans (le_add_of_nonneg_right nn)
    cases t with
    | zero => simpa [failureScore,Score.cost,run,timeout,ProbComp.expectReal_pure,
        Score.timed,Score.eval,Score.pay] using small
    | succ t =>
      obtain _|u := u
      · omega
      rcases place.transition out x with bad|⟨eq,valid,stop⟩|⟨same,no⟩
      · simpa [failureScore,Score.cost,run,bad,timeout,ProbComp.expectReal_pure,
          Score.timed,Score.eval,Score.pay] using small
      · by_cases ok : P (x.2.regs out,x.2)
        · have h := (done _ ok valid).le (u+1) le (by omega)
          rw [← eq,Prod.mk.eta] at h
          simpa [failureScore,Score.cost,run,stop,ProbComp.expectReal_pure,
            Score.timed,Score.eval,Score.pay,miss,ok] using h
        simpa [failureScore,Score.cost,run,stop,ProbComp.expectReal_pure,
          Score.timed,Score.eval,Score.pay,miss,ok] using small
      cases h : step s (a.program out) x with
      | halt y => exact (no _ h).elim
      | fault =>
        simpa [failureScore,Score.cost,run,h,timeout,ProbComp.expectReal_pure,
          Score.timed,Score.eval,Score.pay] using small
      | next y =>
        rw [v.next (same.trans h),pay,zero_add,(failureScore P).next h]
        simpa only [failureScore,Score.timed,Score.pay,mul_zero,zero_add] using
          ih t (by omega) (x := y) u (by omega) (by omega)
      | draw k =>
        by_cases fit : s.cost ≤ t
        · rw [v.draw (same.trans h) (by omega),pay,zero_add,(failureScore P).draw h fit,
              show (failureScore P).pay (s.cost+1) 1 = 0 by simp [failureScore,Score.pay,Score.timed],zero_add]
          apply (mean_mono (g := fun j =>
            (failureScore P).cost (step s (a.program out)) (t-s.cost) (k j) + δ) (fun j =>
              ih (t-s.cost) (by omega) (x := k j) (u-s.cost) (by omega) (by omega))).trans
          rw [mean_add,mean_const]
        simpa [failureScore,Score.cost,run,h,fit,timeout,ProbComp.expectReal_pure,
          Score.timed,Score.eval,Score.pay] using small

end
end RAMLib.Online.Flat
