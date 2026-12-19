import RealRAM.BitTape

/-! A sequential backend. Data arrive in prefix codes on a stack.
All traversal programs are regular, including scans of nested lists. -/
namespace RealRAM.Wire
abbrev Word := List Bool

inductive Shape where
  | unit
  | bit
  | seq (x y : Shape)
  | many (x : Shape)

inductive Reads : Shape → Word → Prop
  | unit : Reads .unit []
  | bit (b : Bool) : Reads .bit [b]
  | seq {x y s t} : Reads x s → Reads y t → Reads (.seq x y) (s ++ t)
  | nil {x} : Reads (.many x) [false]
  | cons {x s t} : Reads x s → Reads (.many x) t → Reads (.many x) (true :: (s ++ t))

class Format (X : Type) where
  shape : Shape
  encode : X → Word
  valid : ∀ x, Reads shape (encode x)

export Format (encode valid)

variable {X Y Z : Type} [Format X] [Format Y] [Format Z]
def shape (X : Type) [Format X] := Format.shape (X := X)

instance : Format Bool := ⟨.bit,fun b => [b],Reads.bit⟩
instance : Format Unit := ⟨.unit,fun _ => [],fun _ => .unit⟩
def unary : ℕ → Word
  | 0 => [false]
  | n+1 => true :: unary n

instance : Format ℕ where
  shape := .many .unit
  encode := unary
  valid n := by
    induction n with
    | zero => exact .nil
    | succ n ih => exact .cons .unit ih

instance : Format (X × Y) where
  shape := .seq (shape X) (shape Y)
  encode p := encode p.1 ++ encode p.2
  valid p := .seq (valid p.1) (valid p.2)

def series : List X → Word
  | [] => [false]
  | a::l => true :: (encode a ++ series l)

instance : Format (List X) where
  shape := .many (shape X)
  encode := series
  valid l := by
    induction l with
    | nil => exact .nil
    | cons a l ih => exact .cons (valid a) ih

inductive Route where | discard | left | right | both
  deriving DecidableEq

/-- The first stack is data. The other stacks are empty between instructions. -/
structure Stacks where
  data : Word
  l : Word := []
  r : Word := []

def route (m : Route) (w : Word) (s : Stacks) : Stacks :=
  ⟨s.data, if m = .left ∨ m = .both then w.reverse ++ s.l else s.l,
    if m = .right ∨ m = .both then w.reverse ++ s.r else s.r⟩

theorem route_append (m : Route) (x y : Word) (s : Stacks) :
    route m (x ++ y) s = route m y (route m x s) := by
  cases m <;> simp [route]

/-- The scan's finite control has a transfer state and a loop per
subshape. A many node consumes one tag before deciding to exit. -/
inductive Scan (m : Route) : Shape → Stacks → Stacks → ℕ → Prop
  | unit (s) : Scan m .unit s s 0
  | bit (b d l r) : Scan m .bit ⟨b::d,l,r⟩ (route m [b] ⟨d,l,r⟩) 1
  | seq {x y s t u i j} : Scan m x s t i → Scan m y t u j → Scan m (.seq x y) s u (i+j)
  | nil {x d l r} : Scan m (.many x) ⟨false::d,l,r⟩ (route m [false] ⟨d,l,r⟩) 1
  | cons {x d l r t u i j} : Scan m x (route m [true] ⟨d,l,r⟩) t i →
      Scan m (.many x) t u j → Scan m (.many x) ⟨true::d,l,r⟩ u (1+(i+j))

theorem scan {x w} (h : Reads x w) (m : Route) (d l r : Word) :
    Scan m x ⟨w++d,l,r⟩ (route m w ⟨d,l,r⟩) w.length := by
  induction h generalizing d l r with
  | unit => simpa [route] using (Scan.unit (m := m) ⟨d,l,r⟩)
  | bit b => exact .bit b d l r
  | nil => exact .nil
  | @seq x y a b _ _ f g =>
    rw [List.append_assoc,List.length_append,route_append]
    exact .seq (f (b++d) l r) (g d _ _)
  | @cons x a b _ _ f g =>
    change Scan m _ (([true] ++ (a ++ b)) ++ d |> fun w => Stacks.mk w l r)
      (route m ([true] ++ (a ++ b)) _) _
    rw [List.append_assoc,List.append_assoc,route_append,route_append]
    simp only [List.singleton_append,List.length_cons,List.length_append,add_comm _ 1]
    exact .cons (f (b++d) _ _) (g d _ _)

/-- Restore the left scratch tape until blank, then the right. -/
inductive Rewind : Stacks → Stacks → ℕ → Prop
  | done (d) : Rewind ⟨d,[],[]⟩ ⟨d,[],[]⟩ 1
  | left {d b l r u k} : Rewind ⟨b::d,l,r⟩ u k → Rewind ⟨d,b::l,r⟩ u (1+k)
  | right {d b r u k} : Rewind ⟨b::d,[],r⟩ u k → Rewind ⟨d,[],b::r⟩ u (1+k)

theorem rewind (d l r : Word) :
    Rewind ⟨d,l,r⟩ ⟨r.reverse ++ (l.reverse ++ d),[],[]⟩ (l.length+r.length+1) := by
  induction l generalizing d with
  | nil =>
    induction r generalizing d with
    | nil => exact .done _
    | cons b r ih =>
      simpa [add_assoc,add_comm,add_left_comm] using Rewind.right (d := d) (b := b) (ih (b::d))
  | cons b l ih =>
    simpa [add_assoc,add_comm,add_left_comm] using Rewind.left (d := d) (b := b) (ih (b::d))

/-- A fixed stack program. Local instructions use only top symbols.
The two routing macros require the low-level traces below. -/
inductive Op where
  | skip | push (b : Bool) | branch (t f : Op) | loop (body : Op)
  | seq (a b : Op)
  | drop (x : Shape) | dup (x : Shape) | swap (x y : Shape)

abbrev Log := List ℕ
def ticks (l : Log) := (l.map fun n => 2*(3*n+1)).sum

/-- Each entry is the number of bits inspected by a routing macro,
or zero for a single control action. Control flow is data dependent. -/
inductive Run : Op → Word → Word → Log → Prop
  | skip (d) : Run .skip d d []
  | push (b d) : Run (.push b) d (b::d) [0]
  | seq {p q d e f l k} : Run p d e l → Run q e f k → Run (.seq p q) d f (l++k)
  | branch {p q b d e l} : Run (if b then p else q) d e l →
      Run (.branch p q) (b::d) e (0::l)
  | stop {p d} : Run (.loop p) (false::d) d [0]
  | loop {p d e f l k} : Run p d e l → Run (.loop p) e f k →
      Run (.loop p) (true::d) f (0::l++k)
  | drop {x w} (d) : Reads x w → Run (.drop x) (w++d) d [w.length]
  | dup {x w} (d) : Reads x w → Run (.dup x) (w++d) (w++(w++d)) [w.length]
  | swap {x y u v} (d) : Reads x u → Reads y v →
      Run (.swap x y) (u++(v++d)) (v++(u++d)) [u.length+v.length]

/-- Actual execution, with at most two tape ticks per transition. -/
inductive Execute : Op → Word → Word → ℕ → Prop
  | skip (d) : Execute .skip d d 0
  | push (b d) : Execute (.push b) d (b::d) 2
  | seq {p q d e f l k} : Execute p d e l → Execute q e f k → Execute (.seq p q) d f (l+k)
  | branch {p q b d e l} : Execute (if b then p else q) d e l →
      Execute (.branch p q) (b::d) e (2+l)
  | stop {p d} : Execute (.loop p) (false::d) d 2
  | loop {p d e f l k} : Execute p d e l → Execute (.loop p) e f k →
      Execute (.loop p) (true::d) f (2+(l+k))
  | drop {x d s e i j} : Scan .discard x ⟨d,[],[]⟩ s i →
      Rewind s ⟨e,[],[]⟩ j → Execute (.drop x) d e (2*(i+j))
  | dup {x d s e i j} : Scan .both x ⟨d,[],[]⟩ s i →
      Rewind s ⟨e,[],[]⟩ j → Execute (.dup x) d e (2*(i+j))
  | swap {x y d s t e i j k} : Scan .left x ⟨d,[],[]⟩ s i →
      Scan .right y s t j → Rewind t ⟨e,[],[]⟩ k → Execute (.swap x y) d e (2*(i+j+k))

theorem simulate {p d e l} (h : Run p d e l) : ∃ k ≤ ticks l, Execute p d e k := by
  induction h with
  | skip => exact ⟨_,le_rfl,.skip _⟩
  | push => exact ⟨_,le_rfl,.push _ _⟩
  | stop => exact ⟨_,le_rfl,.stop⟩
  | seq _ _ a b =>
    obtain ⟨i,hi,u⟩ := a
    obtain ⟨j,hj,v⟩ := b
    exact ⟨_,by simpa [ticks] using Nat.add_le_add hi hj,.seq u v⟩
  | branch _ a =>
    obtain ⟨i,hi,u⟩ := a
    exact ⟨_,by simpa [ticks,add_comm] using Nat.add_le_add_left hi 2,.branch u⟩
  | loop _ _ a b =>
    obtain ⟨i,hi,u⟩ := a
    obtain ⟨j,hj,v⟩ := b
    exact ⟨_,by simpa [ticks,add_assoc,add_comm,add_left_comm] using
      Nat.add_le_add_left (Nat.add_le_add hi hj) 2,.loop u v⟩
  | @drop x w d h =>
    exact ⟨_,by simp [ticks]; omega,.drop (scan h .discard d [] []) (.done _)⟩
  | @dup x w d h =>
    have f := scan h .both d [] []
    simp [route] at f
    have g := Execute.dup f (rewind d w.reverse w.reverse)
    simp [List.reverse_reverse] at g
    exact ⟨_,by simp [ticks]; omega,g⟩
  | @swap x y u v d a b =>
    have f := scan a .left (v++d) [] []
    have j := scan b .right d u.reverse []
    simp [route] at f j
    have g := Execute.swap f j
      (rewind d u.reverse v.reverse)
    simp at g
    exact ⟨_,by simp [ticks]; omega,g⟩

theorem bound (l : Log) (w : ℕ) (h : ∀ j ∈ l, j ≤ w) :
    ticks l ≤ l.length * (6*w+2) := by
  induction l with
  | nil => simp [ticks]
  | cons i l ih =>
    have g := h i (by simp)
    have u := ih fun j hj => h j (by simp [hj])
    simp only [ticks,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

end RealRAM.Wire
