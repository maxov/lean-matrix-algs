module
public import Algorithms.Machine.Randomness.Sampling.Meter
public import Algorithms.Foundations.Probability.Finite

/-! Adaptive prefix consumers. An answer stops the source. The law of
the result and the actual query count can be proved on a full uniform
tape, even though the source does not query its unused suffix. -/
@[expose] public section
namespace RAMLib
open Cslib

theorem Meter.record_bind {α β : Type} (p : ProbComp α) (f : α → ProbComp β) (j : ℕ) :
    record (p >>= f) j = record p j >>= (fun a => record (f a.1) a.2) := by
  induction p generalizing j with
  | pure => rfl
  | liftBind q f ih =>
    apply congrArg (PFunctor.FreeM.liftBind q)
    exact funext fun a => ih a (j+1)

structure Adaptive (α β : Type) where
  check : {b : ℕ} → (Fin b → α) → Option β
  stable : ∀ {b : ℕ} (x : Fin (b+1) → α) y,
    check (fun i : Fin b => x i.castSucc) = some y → check x = some y

namespace Adaptive
open Random
noncomputable section
variable {α β : Type} {q b : ℕ} (P : Adaptive α β) (e : Fin (q+1) ≃ α)
abbrev Status (α β : Type) (b : ℕ) := β ⊕ (Fin b → α)

def status (x : Fin b → α) : Status α β b :=
  match P.check x with
  | none => .inr x
  | some y => .inl y

def next : Status α β b → ProbComp (Status α β (b+1))
  | .inl y => pure (.inl y)
  | .inr x => (fun c => P.status (Fin.snoc x (e c) : Fin (b+1) → α)) <$> ProbComp.unifFin q

def run : (b : ℕ) → ProbComp (Status α β b)
  | 0 => pure (P.status Fin.elim0)
  | b+1 => run b >>= P.next e

def spent : {b : ℕ} → (Fin b → α) → ℕ
  | 0, _ => 0
  | b+1,x =>
    let y := fun i : Fin b => x i.castSucc
    spent y + (P.check y).isNone.toNat

theorem budget (b : ℕ) :
    (P.run e b).IsQueryBounded b ∧ OracleComp.QueriesSatisfy (· = q) (P.run e b) := by
  induction b with
  | zero => exact ⟨.pure _ _,.pure _⟩
  | succ b ih =>
    rw [run]
    refine ⟨ih.1.bind ?_,ih.2.bind ?_⟩
    · rintro (y|x)
      · exact .pure _ _
      exact .liftBind q _ 0 (fun _ => .pure _ _)
    rintro (y|x)
    · exact .pure _
    exact (OracleComp.QueriesSatisfy.liftBind_iff).mpr ⟨rfl,fun _ => .pure _⟩

variable [Fintype α]

private theorem uniform (f : α → ℝ) :
    (ProbComp.unifFin q).expectReal (fun i => f (e i)) = mean f := by
  refine Eq.trans (b := mean (fun i => f (e i))) ?_ (mean_equiv e (fun _ => rfl))
  rw [ProbComp.expectReal_eq_tsum,ProbComp.eval_unifFin,tsum_fintype]
  simp only [Probability.PMF.uniformOfFintype_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ← Finset.mul_sum,mean,div_eq_inv_mul]

theorem law (b : ℕ) (f : Status α β b × ℕ → ℝ) :
    (Meter.record (P.run e b) 0).expectReal f =
      mean (fun x : Fin b → α => f (P.status x,P.spent x)) := by
  induction b with
  | zero =>
    change (pure (P.status (b := 0) Fin.elim0,0) : ProbComp _).expectReal f = _
    rw [ProbComp.expectReal_pure]
    have eq (x : Fin 0 → α) : x = Fin.elim0 := funext fun i => Fin.elim0 i
    exact (mean_const (α := Fin 0 → α) _).symm.trans
      (congrArg mean (funext fun x => by rw [eq x]; rfl))
  | succ b ih =>
    rw [run,Meter.record_bind,ProbComp.expectReal_bind,ih]
    let E := (Fin.snocEquiv (fun _ : Fin (b+1) => α)).symm.trans (Equiv.prodComm _ _)
    rw [mean_equiv E (g := fun a => f (P.status (E.symm a),P.spent (E.symm a)))
      (fun _ => by rw [Equiv.symm_apply_apply]),mean_prod]
    apply congrArg mean
    funext x
    have old (c : α) : (fun i : Fin b => (E.symm (x,c)) i.castSucc) = x := by
      funext i
      change (Fin.snoc x c : Fin (b+1) → α) i.castSucc = x i
      simp
    change (Meter.record (P.next e (P.status x)) (P.spent x)).expectReal f = _
    unfold status
    cases h : P.check x with
    | some y =>
      have same (c : α) : P.check (E.symm (x,c)) = some y :=
        P.stable _ _ (by rw [old,h])
      change (pure (Sum.inl y,P.spent x) : ProbComp _).expectReal f = _
      rw [ProbComp.expectReal_pure]
      have : Nonempty α := ⟨e 0⟩
      simp only [same,spent,old,h,Option.isNone_some,Bool.toNat_false,add_zero,mean_const]
    | none =>
      change ((fun i => (P.status (E.symm (x,e i)),P.spent x+1)) <$>
        ProbComp.unifFin q).expectReal f = _
      rw [ProbComp.expectReal_map,uniform e (fun c => f (P.status (E.symm (x,c)),P.spent x+1))]
      apply congrArg mean
      funext c
      simp only [spent,old,h]
      rfl

end
end Adaptive
end RAMLib
