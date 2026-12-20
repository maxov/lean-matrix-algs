import MatrixAlgorithms.Banked.BitDot

namespace RealRAM.Bit

/-- A tape is centered on the head. Negative indices are to its left. -/
abbrev Tape (α : Type) := ℤ → Option α

def tape {α : Type} (l : List α) : Tape α := fun i =>
  if 0 ≤ i then l[i.toNat]? else none

inductive Move where | left | stay | right
def offset : Move → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

def tick {α : Type} (t : Tape α) (write : Option α) (move : Move) : Tape α :=
  fun i => if i + offset move = 0 then write else t (i + offset move)

variable {α : Type}
@[simp] theorem stay (t : Tape α) : tick t (t 0) .stay = t := by
  funext i
  simp [tick,offset]
  intro h
  rw [h]

theorem push (l : List α) (x : α) :
    tick (tick (tape l) (tape l 0) .left) (some x) .stay = tape (x::l) := by
  funext i
  simp only [tick,offset,tape,add_zero]
  by_cases e : i = 0
  · subst i; simp
  by_cases h : i < 0
  · simp [e,show i + -1 ≠ 0 by omega,show ¬ 0 ≤ i + -1 by omega,not_le.mpr h]
  rw [ite_eq_right e,ite_eq_left (show 0 ≤ i by omega),show i.toNat = (i + -1).toNat+1 by omega,List.getElem?_cons_succ]
  simp [show 0 ≤ i + -1 by omega]
  intro eq; simp [eq]

theorem pop (l : List α) (x : α) :
    tick (tape (x::l)) none .right = tape l := by
  funext i
  simp only [tick,offset,tape]
  by_cases h : i < 0
  · split <;> simp [show ¬ 0 ≤ i by omega]; omega
  rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_left (by omega),
    show (i+1).toNat = i.toNat+1 by omega,List.getElem?_cons_succ]

inductive Edit : List α → List α → Prop where
  | keep (l : List α) : Edit l l
  | push (l : List α) (x : α) : Edit l (x::l)
  | pop (l : List α) (x : α) : Edit (x::l) l

/-- At most two simultaneous head moves suffice, including writes.
Padding by stay makes the seven tracks synchronous. -/
theorem Edit.ticks {x y : List α} (h : Edit x y) :
    ∃ a b d e, tick (tick (tape x) a d) b e = tape y := by
  cases h with
  | keep l => exact ⟨_,_,.stay,.stay,by rw [stay,stay]⟩
  | push l x => exact ⟨_,_,_,_,Bit.push _ _⟩
  | pop l x => exact ⟨none,tape y 0,.right,.stay,by rw [Bit.pop,stay]⟩

structure Tracks where
  input : Stream
  x : Bits
  y : Bits
  pos : Bits
  neg : Bits
  ry : Bits
  ra : Bits

def select (s : Stream) (f : Bool) (x y a z u v : Bits) : Tracks :=
  ⟨s,x,y,if f then z else a,if f then a else z,u,v⟩

def tracks : Config → Tracks
  | .ready s p q => ⟨s,[],[],p,q,[],[]⟩
  | .readX s f x a z => select s f x [] a z [] []
  | .readY s f x y a z | .multiply s f x y a z => select s f x y a z [] []
  | .adding s f x y a z u v _ => select s f x y a z u v
  | .restoreY s f x y z u v => select s f x y [] z u v
  | .restoreA s f x y a z v => select s f x y a z [] v
  | .halt p q => ⟨[],[],[],p,q,[],[]⟩
  | .fault => ⟨[],[],[],[],[],[],[]⟩

def Adjacent (t u : Tracks) := Edit t.input u.input ∧ Edit t.x u.x ∧ Edit t.y u.y ∧
  Edit t.pos u.pos ∧ Edit t.neg u.neg ∧ Edit t.ry u.ry ∧ Edit t.ra u.ra

theorem locality (c : Config) (h : step c ≠ .fault) : Adjacent (tracks c) (tracks (step c)) := by
  unfold step at h ⊢
  split at h <;> simp_all only [reduceCtorEq,ne_eq,not_false_eq_true]
  all_goals try contradiction
  all_goals try split_ifs
  all_goals
    simp only [Adjacent,finish,tracks,select]
    repeat' first | split | apply And.intro | exact Edit.keep _ | exact Edit.pop _ _ | exact Edit.push _ _
  all_goals simp_all
  all_goals exact Edit.keep _

def Moves (x y : List α) := ∃ a b d e, tick (tick (tape x) a d) b e = tape y

def TwoTicks (s t : Tracks) :=
  Moves s.input t.input ∧ Moves s.x t.x ∧ Moves s.y t.y ∧ Moves s.pos t.pos ∧
    Moves s.neg t.neg ∧ Moves s.ry t.ry ∧ Moves s.ra t.ra

/-- Each edge executes the fixed transition table and has a simultaneous
two-tick tape realization. -/
inductive Execution : Config → Config → ℕ → Prop where
  | done (p q : Bits) : Execution (.halt p q) (.halt p q) 0
  | next {c t : Config} {k : ℕ} : TwoTicks (tracks c) (tracks (step c)) →
      Execution (step c) t k → Execution c t (2+k)

theorem simulate {c : Config} {p q : Bits} {k : ℕ} (h : step^[k] c = .halt p q) :
    Execution c (.halt p q) (2*k) := by
  induction k generalizing c with
  | zero => change c = _ at h; subst c; exact .done _ _
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h
    have valid : step c ≠ .fault := by
      intro bad
      rw [bad,Function.iterate_fixed (show step .fault = .fault by rfl)] at h
      contradiction
    obtain ⟨a,b,d,e,f,g,i⟩ := locality c valid
    rw [Nat.mul_succ,add_comm]
    exact .next ⟨a.ticks,b.ticks,d.ticks,e.ticks,f.ticks,g.ticks,i.ticks⟩ (ih h)

theorem tapeDot {n b : ℕ} {x y : Fin n → ℤ} (hx : IntegerDot.Small x b)
    (hy : IntegerDot.Small y b) :
    ∃ u v k, k ≤ 146*scale n b ∧
      Execution (.ready (stream (pairs x y)) [] []) (.halt u v) k ∧
      answer u v = IntegerDot.dot x y := by
  obtain ⟨u,v,⟨k,l,e⟩,out⟩ := paired hx hy
  exact ⟨u,v,2*k,by omega,simulate e,out⟩

end RealRAM.Bit
