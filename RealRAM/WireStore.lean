import BitComplexity.WireArithmetic
import RealRAM.RationalRAM

namespace BitComplexity.Wire
open RealRAM

variable {X Y Z : Type} [Format X] [Format Y] [Format Z]

structure Arrow (X Y : Type) [Format X] [Format Y] where
  eval : X → Y
  proc : Proc eval

namespace Arrow
def lift {f : X → Y} (p : Proc f) : Arrow X Y := ⟨f,p⟩
def id (X : Type) [Format X] := lift (Proc.self X)
def fst (X Y : Type) [Format X] [Format Y] := lift (Proc.fst X Y)
def snd (X Y : Type) [Format X] [Format Y] := lift (Proc.snd X Y)
def pure (X : Type) [Format X] (y : Y) := lift (Proc.const X y)
def pair (x : Arrow X Y) (y : Arrow X Z) : Arrow X (Y × Z) := lift (x.proc.pair y.proc)
def after (y : Arrow Y Z) (x : Arrow X Y) : Arrow X Z := lift (x.proc.thenDo y.proc)
def ite (b : Arrow X Bool) (u v : Arrow X Y) := lift (b.proc.cond u.proc v.proc)
def iterate (f : Arrow X X) := lift f.proc.iter
end Arrow

abbrev Key := ℕ × ℕ
abbrev Table (X : Type) := List (Key × X)
abbrev Store := Table ℕ × Table Q

/-- A write prepends an entry. Most recent duplicate wins. -/
def lookup (z : X) (k : Key) : Table X → X
  | [] => z
  | (i,v)::l => if i = k then v else lookup z k l

def decode (s : Store) : Rational.State :=
  ⟨fun b i => lookup 0 (b,i) s.1,fun b i => Q.val (lookup (Q.ofNat 0) (b,i) s.2)⟩

def saveN (s : Store) (b i v : ℕ) : Store := (((b,i),v)::s.1,s.2)
def saveQ (s : Store) (b i : ℕ) (v : Q) : Store := (s.1,((b,i),v)::s.2)

theorem decodeN (s : Store) (b i v : ℕ) :
    decode (saveN s b i v) = Rational.storeNat (decode s) b i v := by
  simp only [decode,saveN,Rational.storeNat,Rational.State.mk.injEq,and_true]
  funext a j
  by_cases h : a = b <;> by_cases g : j = i <;> simp [h,g,lookup] <;> grind

theorem decodeQ (s : Store) (b i : ℕ) (v : Q) :
    decode (saveQ s b i v) = Rational.store (decode s) b i (Q.val v) := by
  simp only [decode,saveQ,Rational.store,Rational.State.mk.injEq,true_and]
  funext a j
  by_cases h : a = b <;> by_cases g : j = i <;> simp [h,g,lookup] <;> grind

namespace Proc
def reverse (X : Type) [Format X] : Proc (@List.reverse X) :=
  (((self (List X)).pair (const _ ([] : List X))).thenDo (cons X).fold).change (by
    intro l
    have g (l v : List X) : l.foldl (fun a b => b::a) v = l.reverse ++ v := by
      induction l generalizing v <;> simp [*]
    exact (g l []).trans (List.append_nil _))

def sameKey {f g : X → Key} (a : Proc f) (b : Proc g) :
    Proc (fun z => decide (f z = g z)) :=
  (both ((a.thenDo (fst _ _)).eq (b.thenDo (fst _ _)))
    ((a.thenDo (snd _ _)).eq (b.thenDo (snd _ _)))).change
    (by intro; simp [Prod.ext_iff])

def chooseEntry (X : Type) [Format X] :
    Proc (fun z : (Key × X) × Key × X =>
      (z.2.1,if z.1.1 = z.2.1 then z.1.2 else z.2.2)) :=
  let l := fst (Key × X) (Key × X)
  let r := snd (Key × X) (Key × X)
  let key := r.thenDo (fst _ _)
  (key.pair ((sameKey (l.thenDo (fst _ _)) key).cond
    (l.thenDo (snd _ _)) (r.thenDo (snd _ _)))).change (by intro; simp)

def fetch (z : X) : Proc (fun a : Key × Table X => lookup z a.1 a.2) :=
  ((((snd Key (Table X)).thenDo (reverse _)).pair ((fst _ _).pair (const _ z))).thenDo
    ((chooseEntry X).fold.thenDo (snd _ _))).change (by
      rintro ⟨k,l⟩
      suffices l.reverse.foldl (fun (t : Key × X) (a : Key × X) =>
          (t.1,if a.1 = t.1 then a.2 else t.2)) (k,z) = (k,lookup z k l) from
        congrArg Prod.snd this
      induction l with
      | nil => rfl
      | cons a l ih => cases a; simp [ih,lookup])

end Proc

variable {E : Type} [Format E]

def memory (E : Type) [Format E] := Proc.snd E Store
def address (b : ℕ) (i : Arrow (E × Store) ℕ) := (Proc.const _ b).pair i.proc

def loadNat (b : ℕ) (i : Arrow (E × Store) ℕ) : Arrow (E × Store) ℕ :=
  .lift (((address b i).pair ((memory E).thenDo (.fst _ _))).thenDo (.fetch 0))

def loadQ (b : ℕ) (i : Arrow (E × Store) ℕ) : Arrow (E × Store) Q :=
  .lift (((address b i).pair ((memory E).thenDo (.snd _ _))).thenDo (.fetch (Q.ofNat 0)))

def writeNat (b : ℕ) (i v : Arrow (E × Store) ℕ) : Arrow (E × Store) Store :=
  let entry := (address b i).pair v.proc
  let table := (memory E).thenDo (.fst _ _)
  .lift (((entry.pair table).thenDo (.cons _)).pair ((memory E).thenDo (.snd _ _)))

def writeQ (b : ℕ) (i : Arrow (E × Store) ℕ) (v : Arrow (E × Store) Q) : Arrow (E × Store) Store :=
  let entry := (address b i).pair v.proc
  let table := (memory E).thenDo (.snd _ _)
  .lift (((memory E).thenDo (.fst _ _)).pair ((entry.pair table).thenDo (.cons _)))

end BitComplexity.Wire
