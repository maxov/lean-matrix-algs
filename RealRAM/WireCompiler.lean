import RealRAM.WireExpr

namespace BitComplexity.Wire
open RealRAM
variable {X E : Type} [Format X] [Format E] {d : ℕ}

def guarded (g : X → Bool) (f : X → X) : ℕ → X → X
  | 0,x => x
  | n+1,x => if g x then x else guarded g f n (f x)

def advance (g : Arrow X Bool) (f : Arrow X X) :=
  let state := Arrow.snd ℕ X
  (g.after state).ite ((Arrow.pure _ 0).pair state)
    ((Arrow.fst ℕ X).pair (f.after state))

def early (g : Arrow X Bool) (f : Arrow X X) :
    Proc (fun z : ℕ × X => guarded g.eval f.eval z.1 z.2) where
  code := .loop (advance g f).proc.code
  runs := by
    rintro ⟨n,x⟩ d
    rw [Proc.prod]
    dsimp only
    suffices ∃ l j, j ≤ n ∧ Paid.Bounded (advance g f).proc.code
        (encode n ++ (encode x ++ d)) (encode (guarded g.eval f.eval n x) ++ d) l j by
      obtain ⟨_,j,h,u⟩ := this
      exact ⟨_,u.paid (by rw [List.length_append,unary_size]; omega)⟩
    induction n generalizing x with
    | zero => exact ⟨_,0,le_rfl,.stop⟩
    | succ n ih =>
      obtain ⟨_,a⟩ := (advance g f).proc.runs (n,x) d
      change Paid _ (encode (n,x) ++ d)
        (encode (if g.eval x then (0,x) else (n,f.eval x)) ++ d) _ at a
      rw [Proc.prod] at a
      rw [guarded]
      split
      next h => rw [ite_eq_left h,Proc.prod] at a; exact ⟨_,1,by omega,.loop a .stop⟩
      next h =>
        rw [ite_eq_right h,Proc.prod] at a
        obtain ⟨_,j,le,b⟩ := ih (f.eval x)
        exact ⟨_,j+1,by omega,.loop a b⟩

abbrev Stmt (E : Type) [Format E] := Arrow (E × Store) Store
def hold (p : Stmt E) := (Arrow.fst E Store).pair p

def bind (a : Scope d E) : Scope (d+1) (ℕ × E) :=
  Fin.cases (Arrow.fst _ _) fun i => (a i).after (Arrow.snd _ _)

def next (p : Stmt (ℕ × E)) :=
  let f := Arrow.fst (ℕ × E) Store
  let n := (Arrow.fst _ _).after f
  let e := (Arrow.snd _ _).after f
  (((Arrow.lift Proc.inc).after n).pair e).pair p

def counted (n : Arrow (E × Store) ℕ) (p : Stmt (ℕ × E)) : Stmt E :=
  let init := ((Arrow.pure _ 0).pair (Arrow.fst E Store)).pair (Arrow.snd E Store)
  (Arrow.snd _ _).after ((next p).iterate.after (n.pair init))

def stopLoop (n : Arrow (E × Store) ℕ) (g : Arrow (E × Store) Bool) (p : Stmt E) : Stmt E :=
  (Arrow.snd _ _).after ((Arrow.lift (early g (hold p))).after (n.pair (Arrow.id _)))

def lower : {d : ℕ} → Cmd d → {E : Type} → [Format E] → Scope d E → Stmt E
  | _,.skip,_,_,_ => Arrow.snd _ _
  | _,.storeNat b i v,_,_,a => writeNat b (number a i) (number a v)
  | _,.store b i v,_,_,a => writeQ b (number a i) (real a v)
  | _,.seq p q,_,_,a => (lower q a).after (hold (lower p a))
  | _,.branch t p q,_,_,a => (guard a t).ite (lower p a) (lower q a)
  | _,.block p,_,_,_ => lower p Fin.elim0
  | _,.forRange n p,_,_,a => counted (number a n) (lower p (bind a))
  | _,.guardedLoop n g p,_,_,a => stopLoop (number a n) (guard a g) (lower p a)

theorem env_bind (a : Scope d E) (e : E) (k : ℕ) :
    env (bind a) (k,e) = push k (env a e) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem correct (p : Cmd d) (a : Scope d E) (e : E) (s : Store) :
    decode ((lower p a).eval (e,s)) = (Rational.execute p (env a e) (decode s)).value := by
  induction p generalizing E s with
  | skip => rfl
  | storeNat b i v =>
    change decode (saveN s b ((number a i).eval (e,s)) ((number a v).eval (e,s))) = _
    rw [decodeN,number_eq,number_eq]
    rfl
  | store b i v =>
    change decode (saveQ s b ((number a i).eval (e,s)) ((real a v).eval (e,s))) = _
    rw [decodeQ,number_eq,real_eq]
    rfl
  | seq p q hp hq =>
    change decode ((lower q a).eval (e,(lower p a).eval (e,s))) = _
    rw [hq,hp]
    rfl
  | branch t p q hp hq =>
    change decode (if (guard a t).eval (e,s) then (lower p a).eval (e,s)
      else (lower q a).eval (e,s)) = _
    simp only [guard_eq,Rational.execute,Rational.guardEval]
    split <;> [apply hp; apply hq]
  | block p ih =>
    have h : env (E := E) (d := 0) Fin.elim0 e = emptyEnv := Subsingleton.elim _ _
    simpa only [h,lower,Rational.execute] using ih (E := E) Fin.elim0 e s
  | forRange n p ih =>
    let f := (next (lower p (bind a))).eval
    let b := fun i => Rational.execute p (push i (env a e))
    have aux (k : ℕ) :
        (f^[k] ((0,e),s)).1 = (k,e) ∧
        decode (f^[k] ((0,e),s)).2 = (Rational.loop b (decode s) k).value := by
      induction k with
      | zero => exact ⟨rfl,rfl⟩
      | succ k hk =>
        rw [Function.iterate_succ_apply']
        generalize u : f^[k] ((0,e),s) = z
        rw [u] at hk
        obtain ⟨⟨i,x⟩,m⟩ := z
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj hk.1
        refine ⟨rfl,?_⟩
        change decode ((lower p (bind a)).eval ((_,_),m)) = _
        rw [ih,env_bind]
        simp only [Rational.loop,b,← hk.2]
    change decode (f^[(number a n).eval (e,s)] ((0,e),s)).2 = _
    rw [number_eq]
    exact (aux _).2
  | guardedLoop n g p ih =>
    have aux (k : ℕ) (m : Store) :
        decode (guarded (guard a g).eval (hold (lower p a)).eval k (e,m)).2 =
          (Rational.early (Rational.guardEval g (env a e))
            (Rational.execute p (env a e)) k (decode m)).value := by
      induction k generalizing m with
      | zero => rfl
      | succ k hk =>
        simp only [guarded,guard_eq,Rational.early,Rational.guardEval]
        split
        · rfl
        have h := hk ((lower p a).eval (e,m))
        rw [ih] at h
        exact h
    change decode (guarded (guard a g).eval (hold (lower p a)).eval
      ((number a n).eval (e,s)) (e,s)).2 = _
    rw [number_eq]
    exact aux _ _

end BitComplexity.Wire
