module
public import Algorithms.Foundations.Probability.Risk

/-! Conditional sampling for state-dependent finite laws. Each transition
gets a fresh draw from the law selected by the current state. -/
@[expose] public section
noncomputable section
namespace SC

structure DrawLaw (Ω : Type) where
  mean : (Ω → ℝ) → ℝ
  mono : ∀ {f g}, (∀ a, f a ≤ g a) → mean f ≤ mean g
  add : ∀ f g, mean (fun a => f a + g a) = mean f + mean g
  const : ∀ c, mean (fun _ => c) = c

namespace DrawLaw
variable {Ω S : Type} (law : S → DrawLaw Ω) (step : S → Ω → S)

def fixed (a : Ω) : DrawLaw Ω :=
  ⟨fun f => f a,fun h => h a,fun _ _ => rfl,fun _ => rfl⟩

theorem miss_mono (a : DrawLaw Ω) {P Q : Ω → Prop} (imp : ∀ x, P x → Q x) :
    a.mean (fun x => miss (Q x)) ≤ a.mean (fun x => miss (P x)) := by
  apply a.mono
  intro x
  by_cases h : P x
  · simp [miss,h,imp x h]
  simp only [miss,h,ite_false]
  split <;> norm_num

/-- Draw a pair, selecting the law of the second component after the first. -/
def pair {Ψ : Type} (a : DrawLaw Ω) (b : Ω → DrawLaw Ψ) : DrawLaw (Ω × Ψ) where
  mean f := a.mean fun x => (b x).mean fun y => f (x,y)
  mono h := a.mono fun x => (b x).mono fun y => h (x,y)
  add f g := by simp only [DrawLaw.add]
  const c := by simp only [DrawLaw.const]

/-- Project an adaptive pair back to its first draw. -/
theorem pair_fst {Ψ : Type} (a : DrawLaw Ω) (b : Ω → DrawLaw Ψ) (f : Ω → ℝ) :
    (a.pair b).mean (fun t => f t.1) = a.mean f := by
  simp only [pair,DrawLaw.const]

theorem first_miss_le {Ψ : Type} (a : DrawLaw Ω) (b : Ω → DrawLaw Ψ)
    {P : Ω → Prop} {Q : Ω × Ψ → Prop} (h : ∀ t, Q t → P t.1) :
    a.mean (fun u => miss (P u)) ≤ (a.pair b).mean (fun t => miss (Q t)) := by
  rw [← pair_fst a b]
  exact (a.pair b).miss_mono (Q := fun t => P t.1) h

def tape : (n : ℕ) → S → DrawLaw (Fin n → Ω)
  | 0,_ => fixed Fin.elim0
  | n+1,s =>
    let tail := fun w => tape n (step s w)
    { mean := fun f => (law s).mean (fun w => (tail w).mean (fun t => f (Fin.cons w t)))
      mono := fun h => (law s).mono fun w => (tail w).mono fun t => h _
      add := fun f g => by simp only [DrawLaw.add]
      const := fun c => by simp only [DrawLaw.const] }

/-- Combine failure bounds when the second law depends on the first draw. -/
theorem risk_then {Ψ : Type} (a : DrawLaw Ω) (b : Ω → DrawLaw Ψ)
    {P : Ω → Prop} {Q : Ω → Ψ → Prop} {p q : ℝ}
    (first : a.mean (fun x => miss (P x)) ≤ p) (nn : 0 ≤ q)
    (next : ∀ x, P x → (b x).mean (fun y => miss (Q x y)) ≤ q) :
    a.mean (fun x => (b x).mean (fun y => miss (Q x y))) ≤ p + q := by
  refine le_trans ?_ (add_le_add first le_rfl)
  rw [← a.const q,← a.add]
  apply a.mono
  intro x
  by_cases ok : P x
  · simpa only [miss,ite_eq_left ok,zero_add] using next x ok
  refine le_trans (b := 1) ?_ (by simp [miss,ok,nn])
  rw [← (b x).const 1]
  apply DrawLaw.mono
  intro y
  unfold miss
  split <;> simp

/-- An adaptive union bound. A bad prefix imposes no invariant or
probability obligation on subsequent requests. -/
theorem during {I : S → Prop} {check : S → Ω → Prop} {ε : ℝ} (nn : 0 ≤ ε)
    (next : ∀ s, I s → (law s).mean (fun w => miss (check s w ∧ I (step s w))) ≤ ε)
    (n : ℕ) {s : S} (start : I s) :
    (tape law step n s).mean (fun t => miss (During step check n s t)) ≤ n*ε := by
  induction n generalizing s with
  | zero => simp [tape,fixed,miss,During]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm _ ε]
    rw [tape]
    refine risk_then (law s) (fun w => tape law step n (step s w)) (next s start)
      (by positivity) ?_
    intro w ok
    simpa only [During,Fin.cons_zero,Fin.tail_cons,ok.1,true_and] using ih ok.2

end DrawLaw
end SC
