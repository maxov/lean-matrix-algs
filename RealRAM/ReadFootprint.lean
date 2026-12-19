import RealRAM.Reusable

namespace RealRAM
noncomputable section

/-- Agreement only where the caller wants identical observations. -/
structure Matches (R : Region) (s t : Memory) : Prop where
  nat : ∀ i, R (.nat i) → s.nat i = t.nat i
  scalar : ∀ i, R (.scalar i) → s.scalar i = t.scalar i

variable {d : ℕ} {ext : Bool} {s t : Memory} {R : Region}

namespace Matches
variable (h : Matches R s t)
include h

theorem write (b i : ℕ) (x : ℝ) : Matches R (s.write b i x) (t.write b i x) := by
  refine ⟨h.nat,fun j hj => ?_⟩
  by_cases e : j = b
  · subst j; simp [Memory.write,h.scalar b hj]
  simp [Memory.write,e,h.scalar j hj]

theorem writeNat (b i x : ℕ) : Matches R (s.writeNat b i x) (t.writeNat b i x) := by
  refine ⟨fun j hj => ?_,h.scalar⟩
  by_cases e : j = b
  · subst j; simp [Memory.writeNat,h.nat b hj]
  simp [Memory.writeNat,e,h.nat j hj]

theorem address (e : Env d) (x : NatExpr d ext) (r : ∀ b, x.reads b → R b) :
    x.read e s = x.read e t ∧ x.peak e s = x.peak e t := by
  induction x with
  | lit | index => exact ⟨rfl,rfl⟩
  | load b i ih =>
    obtain ⟨a,p⟩ := ih (fun _ g => r _ (.inr g))
    simp only [NatExpr.read,NatExpr.peak,a,p,h.nat b (r _ (.inl rfl)),and_self]
  | add _ _ l u | sub _ _ l u | mul _ _ l u | quot _ _ _ l u | rem _ _ _ l u =>
    obtain ⟨a,b⟩ := l (fun _ g => r _ (.inl g))
    obtain ⟨c,d⟩ := u (fun _ g => r _ (.inr g))
    simp only [NatExpr.read,NatExpr.peak,a,b,c,d,and_self]

theorem real (e : Env d) (x : ScalarExpr d ext) (r : ∀ b, x.reads b → R b) :
    x.read e s = x.read e t ∧ x.peak e s = x.peak e t := by
  induction x with
  | zero | one => exact ⟨rfl,rfl⟩
  | cast i =>
    obtain ⟨a,p⟩ := h.address e i r
    simp only [ScalarExpr.read,ScalarExpr.peak,a,p,and_self]
  | load b i =>
    obtain ⟨a,p⟩ := h.address e i (fun _ g => r _ (.inr g))
    simp only [ScalarExpr.read,ScalarExpr.peak,a,p,h.scalar b (r _ (.inl rfl)),and_self]
  | add _ _ l u | sub _ _ l u | mul _ _ l u | div _ _ l u | min _ _ _ l u | max _ _ _ l u =>
    obtain ⟨a,b⟩ := l (fun _ g => r _ (.inl g))
    obtain ⟨c,d⟩ := u (fun _ g => r _ (.inr g))
    simp only [ScalarExpr.read,ScalarExpr.peak,a,b,c,d,and_self]

theorem guard (e : Env d) (g : Test d ext) (r : ∀ b, g.reads b → R b) :
    g.eval e s = g.eval e t := by
  cases g with
  | lt x y | eq x y =>
    obtain ⟨a,b⟩ := h.address e x (fun _ g => r _ (.inl g))
    obtain ⟨c,d⟩ := h.address e y (fun _ g => r _ (.inr g))
    simp only [Test.eval,Test.read,Test.peak,a,b,c,d]
  | below x y | equal x y =>
    obtain ⟨a,b⟩ := h.real e x (fun _ g => r _ (.inl g))
    obtain ⟨c,d⟩ := h.real e y (fun _ g => r _ (.inr g))
    simp only [Test.eval,Test.read,Test.peak,a,b,c,d]

end Matches

def SameRun (R : Region) (a b : Result Memory) :=
  Matches R a.value b.value ∧ a.usage = b.usage

/-- All load sites are covered, including during loops. Changing unobserved
banks preserves both measured resources and every observed output bank. -/
theorem Code.reads_sound (p : Code ext d) (e : Env d) (h : Matches R s t)
    (r : ∀ b, p.reads b → R b) : SameRun R (p.run e s) (p.run e t) := by
  induction p generalizing s t with
  | skip => exact ⟨h,rfl⟩
  | block _ ih => exact ih emptyEnv h r
  | store b i x =>
    obtain ⟨a,b⟩ := h.address e i (fun _ g => r _ (.inl g))
    obtain ⟨c,d⟩ := h.real e x (fun _ g => r _ (.inr g))
    simp only [run,NatExpr.eval,ScalarExpr.eval,a,b,c,d]
    exact ⟨h.write _ _ _,rfl⟩
  | storeNat b i x =>
    obtain ⟨a,b⟩ := h.address e i (fun _ g => r _ (.inl g))
    obtain ⟨c,d⟩ := h.address e x (fun _ g => r _ (.inr g))
    simp only [run,NatExpr.eval,a,b,c,d]
    exact ⟨h.writeNat _ _ _,rfl⟩
  | seq p q l u =>
    obtain ⟨a,b⟩ := l e h (fun _ g => r _ (.inl g))
    obtain ⟨c,d⟩ := u e a (fun _ g => r _ (.inr g))
    exact ⟨c,congrArg₂ Usage.append b d⟩
  | branch g p q l u =>
    simp only [run,h.guard e g (fun _ v => r _ (.inl v))]
    split
    · obtain ⟨a,b⟩ := l e h (fun _ v => r _ (.inr (.inl v)))
      exact ⟨a,congrArg (Usage.append _) b⟩
    · obtain ⟨a,b⟩ := u e h (fun _ v => r _ (.inr (.inr v)))
      exact ⟨a,congrArg (Usage.append _) b⟩
  | forRange n p ih =>
    obtain ⟨a,b⟩ := h.address e n (fun _ v => r _ (.inl v))
    have aux (k : ℕ) : SameRun R (iterations (fun i => p.run (push i e)) s k)
        (iterations (fun i => p.run (push i e)) t k) := by
      induction k with
      | zero => exact ⟨h,rfl⟩
      | succ k hk =>
        obtain ⟨x,y⟩ := ih (push k e) hk.1 (fun _ v => r _ (.inr v))
        exact ⟨x,congrArg₂ Usage.append hk.2 (congrArg (·.append ⟨2,k+1⟩) y)⟩
    simp only [run,NatExpr.eval,a,b]
    exact ⟨(aux _).1,congrArg (Usage.append _) (aux _).2⟩
  | guardedLoop n g p ih =>
    obtain ⟨a,b⟩ := h.address e n (fun _ v => r _ (.inl v))
    have aux (k : ℕ) (s t : Memory) (m : Matches R s t) :
        SameRun R (guarded (g.eval e) (p.run e) k s) (guarded (g.eval e) (p.run e) k t) := by
      induction k generalizing s t with
      | zero => exact ⟨m,rfl⟩
      | succ k hk =>
        simp only [guarded,m.guard e g (fun _ v => r _ (.inr (.inl v)))]
        split
        · exact ⟨m,rfl⟩
        obtain ⟨x,y⟩ := ih e m (fun _ v => r _ (.inr (.inr v)))
        obtain ⟨u,v⟩ := hk _ _ x
        simp only [y,v,SameRun,u,and_self]
    simp only [run,NatExpr.eval,a,b]
    exact ⟨(aux _ _ _ h).1,congrArg (Usage.append _) (aux _ _ _ h).2⟩

end
end RealRAM
