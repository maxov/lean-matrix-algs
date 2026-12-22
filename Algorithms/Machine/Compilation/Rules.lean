import Algorithms.Machine.Compilation.Price

namespace BitComplexity.Wire

variable {X Y Z A B : Type} [Format X] [Format Y] [Format Z] [Format A] [Format B]

/-- An arrow transforms the first encoded object, leaving the suffix in place. -/
structure Proc (f : X → Y) where
  code : Op
  runs : ∀ x d, ∃ l, Paid code (encode x ++ d) (encode (f x) ++ d) l

namespace Proc
variable {f : X → Y} {g : X → Z}

def thenDo (u : Proc f) {v : Y → Z} (w : Proc v) : Proc (fun x => v (f x)) where
  code := .seq u.code w.code
  runs x d := by
    obtain ⟨_,a⟩ := u.runs x d
    obtain ⟨_,b⟩ := w.runs (f x) d
    exact ⟨_,.seq a b⟩

def self (X : Type) [Format X] : Proc (fun x : X => x) :=
  ⟨.skip,fun _ _ => ⟨_,.skip _⟩⟩

def literal : Word → Op
  | [] => .skip
  | b::w => .seq (literal w) (.push b)

theorem literal_run (w d : Word) : ∃ l, Paid (literal w) d (w++d) l := by
  induction w with
  | nil => exact ⟨_,.skip _⟩
  | cons b w ih =>
    obtain ⟨_,u⟩ := ih
    exact ⟨_,.seq u (.push b _)⟩

def const (X : Type) [Format X] (y : Y) : Proc (fun _ : X => y) where
  code := .seq (.drop (shape X)) (literal (encode y))
  runs x d := by
    obtain ⟨_,u⟩ := literal_run (encode y) d
    exact ⟨_,.seq (.drop d (valid x)) u⟩

theorem prod (x : X) (y : Y) (d : Word) :
    encode (x,y) ++ d = encode x ++ (encode y ++ d) := List.append_assoc _ _ _

def fst (X Y : Type) [Format X] [Format Y] : Proc (@Prod.fst X Y) where
  code := .seq (.swap (shape X) (shape Y)) (.drop (shape Y))
  runs := by
    rintro ⟨x,y⟩ d
    rw [prod]
    exact ⟨_,.seq (.swap d (valid x) (valid y)) (.drop _ (valid y))⟩

def snd (X Y : Type) [Format X] [Format Y] : Proc (@Prod.snd X Y) where
  code := .drop (shape X)
  runs := by
    rintro ⟨x,y⟩ d
    rw [prod]
    exact ⟨_,.drop _ (valid x)⟩

def pair (u : Proc f) (v : Proc g) : Proc (fun x => (f x,g x)) where
  code := .seq (.dup (shape X)) <| .seq u.code <| .seq (.swap (shape Y) (shape X)) <|
    .seq v.code (.swap (shape Z) (shape Y))
  runs x d := by
    obtain ⟨_,a⟩ := u.runs x (encode x ++ d)
    obtain ⟨_,b⟩ := v.runs x (encode (f x) ++ d)
    rw [prod]
    exact ⟨_,.seq (.dup _ (valid x)) (.seq a (.seq (.swap d (valid (f x)) (valid x))
      (.seq b (.swap d (valid (g x)) (valid (f x))))) )⟩

def cond {t : X → Bool} {q : X → Y} (u : Proc t) (v : Proc f) (w : Proc q) :
    Proc (fun x => if t x then f x else q x) where
  code := .seq (u.pair (self X)).code (.branch v.code w.code)
  runs x d := by
    obtain ⟨_,a⟩ := (u.pair (self X)).runs x d
    rw [prod] at a
    cases e : t x <;> rw [e] at a
    · obtain ⟨_,b⟩ := w.runs x d
      exact ⟨_,.seq a (.branch (b := false) b)⟩
    obtain ⟨_,b⟩ := v.runs x d
    exact ⟨_,.seq a (.branch (b := true) b)⟩

def iter {f : X → X} (u : Proc f) :
    Proc (fun z : ℕ × X => f^[z.1] z.2) where
  code := .loop (.seq (.swap (shape ℕ) (shape X)) (.seq u.code (.swap (shape X) (shape ℕ))))
  runs := by
    rintro ⟨n,x⟩ d
    rw [prod]
    dsimp only
    suffices ∃ l, Paid.Bounded
        (.seq (.swap (shape ℕ) (shape X)) (.seq u.code (.swap (shape X) (shape ℕ))))
        (encode n ++ (encode x ++ d)) (encode (f^[n] x) ++ d) l n by
      obtain ⟨_,h⟩ := this
      exact ⟨_,h.paid (by simp [unary_size]; omega)⟩
    induction n generalizing x with
    | zero => exact ⟨_,.stop⟩
    | succ n ih =>
      obtain ⟨_,a⟩ := u.runs x (encode n ++ d)
      obtain ⟨_,b⟩ := ih (f x)
      rw [Function.iterate_succ_apply]
      exact ⟨_,.loop (.seq (.swap d (valid n) (valid x))
        (.seq a (.swap d (valid (f x)) (valid n)))) b⟩

def fold {f : A × X → X} (u : Proc f) :
    Proc (fun z : List A × X => z.1.foldl (fun x a => f (a,x)) z.2) where
  code := .loop (.seq (.swap (shape A) (shape (List A))) <|
    .seq (.swap (shape (List A)) (shape (A × X))) <|
    .seq u.code (.swap (shape X) (shape (List A))))
  runs := by
    rintro ⟨l,x⟩ d
    rw [prod]
    dsimp only
    suffices ∃ k, Paid.Bounded
        (.seq (.swap (shape A) (shape (List A))) <|
         .seq (.swap (shape (List A)) (shape (A × X))) <|
         .seq u.code (.swap (shape X) (shape (List A))))
        (encode l ++ (encode x ++ d))
        (encode (l.foldl (fun x a => f (a,x)) x) ++ d) k l.length by
      obtain ⟨_,h⟩ := this
      exact ⟨_,h.paid (by rw [List.length_append]; have := series_size l; omega)⟩
    induction l generalizing x with
    | nil => exact ⟨_,.stop⟩
    | cons a l ih =>
      obtain ⟨_,b⟩ := u.runs (a,x) (encode l ++ d)
      obtain ⟨_,c⟩ := ih (f (a,x))
      have t := Paid.swap d (valid l) (valid (a,x))
      rw [prod] at t
      change ∃ _, Paid.Bounded _ ((true :: (encode a ++ encode l)) ++ (encode x ++ d)) _ _ (l.length+1)
      rw [List.cons_append,List.append_assoc]
      exact ⟨_,.loop (.seq (.swap _ (valid a) (valid l))
        (.seq t (.seq b (.swap d (valid (f (a,x))) (valid l))))) c⟩

def cons (X : Type) [Format X] : Proc (fun a : X × List X => a.1::a.2) :=
  ⟨.push true,fun _ _ => ⟨_,.push true _⟩⟩

def inc : Proc Nat.succ := ⟨.push true,fun _ _ => ⟨_,.push true _⟩⟩
def pred : Proc Nat.pred where
  code := .branch .skip (.push false)
  runs := by
    rintro (_|n) d
    · exact ⟨_,.branch (b := false) (.push false _)⟩
    exact ⟨_,.branch (b := true) (.skip _)⟩

def zeroTest : Proc (fun n : ℕ => decide (n = 0)) where
  code := .branch (const ℕ false).code (.push true)
  runs := by
    rintro (_|n) d
    · exact ⟨_,.branch (b := false) (.push true _)⟩
    obtain ⟨_,u⟩ := (const ℕ false).runs n d
    exact ⟨_,.branch (b := true) u⟩

def left (u : Proc f) (A : Type) [Format A] : Proc (fun z : X × A => f z.1) :=
  (fst X A).thenDo u
def right (u : Proc f) (A : Type) [Format A] : Proc (fun z : A × X => f z.2) :=
  (snd A X).thenDo u

def change {v : X → Y} (u : Proc f) (h : ∀ x, f x = v x) : Proc v :=
  (funext h : f = v) ▸ u

end Proc
end BitComplexity.Wire
