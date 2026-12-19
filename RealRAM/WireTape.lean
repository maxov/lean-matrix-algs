import RealRAM.Wire

namespace RealRAM.Wire
open Bit (tape tick)

abbrev Tape := Bit.Tape Bool
structure Tapes where
  data : Tape
  l : Tape
  r : Tape

def mount (s : Stacks) : Tapes := ⟨tape s.data,tape s.l,tape s.r⟩
def start (w : Word) := mount ⟨w,[],[]⟩

/-- Each of these operations takes two synchronous ticks. -/
def put (x : Tape) (b : Bool) : Tape :=
  tick (tick x (x 0) .left) (some b) .stay
def take (x : Tape) : Tape :=
  let u := tick x none .right
  tick u (u 0) .stay
def wait (x : Tape) : Tape :=
  let u := tick x (x 0) .stay
  tick u (u 0) .stay

def send (m : Route) (b : Bool) (s : Tapes) : Tapes :=
  ⟨take s.data,if m = .left ∨ m = .both then put s.l b else wait s.l,
    if m = .right ∨ m = .both then put s.r b else wait s.r⟩

def emit (b : Bool) (s : Tapes) : Tapes := ⟨put s.data b,wait s.l,wait s.r⟩

/-- Finite control consists of nested sequences, branches, and loops.
Each loop returns to its own tag test. The drain instruction returns
to itself while either scratch head is nonblank. -/
inductive Native where
  | nop | write (b : Bool) | read (m : Route) | drain
  | seq (x y : Native)
  | branch (x y : Native)
  | loop (m : Route) (p : Native)

inductive Steps : Native → Tapes → Tapes → ℕ → Prop
  | nop (s) : Steps .nop s s 0
  | write (b s) : Steps (.write b) s (emit b s) 2
  | read {b} {s : Tapes} (m) : s.data 0 = some b → Steps (.read m) s (send m b s) 2
  | seq {p q s t u i j} : Steps p s t i → Steps q t u j → Steps (.seq p q) s u (i+j)
  | branch {b p q} {s : Tapes} {u i} : s.data 0 = some b →
      Steps (if b then p else q) (send .discard b s) u i → Steps (.branch p q) s u (2+i)
  | stop {m p} {s : Tapes} : s.data 0 = some false → Steps (.loop m p) s (send m false s) 2
  | loop {m p} {s : Tapes} {t u i j} : s.data 0 = some true →
      Steps p (send m true s) t i → Steps (.loop m p) t u j → Steps (.loop m p) s u (2+(i+j))
  | blank {s : Tapes} : s.l 0 = none → s.r 0 = none → Steps .drain s s 2
  | left {b} {s : Tapes} {u i} : s.l 0 = some b →
      Steps .drain ⟨put s.data b,take s.l,wait s.r⟩ u i → Steps .drain s u (2+i)
  | right {b} {s : Tapes} {u i} : s.l 0 = none → s.r 0 = some b →
      Steps .drain ⟨put s.data b,wait s.l,take s.r⟩ u i → Steps .drain s u (2+i)

def scanner (m : Route) : Shape → Native
  | .unit => .nop
  | .bit => .read m
  | .seq x y => .seq (scanner m x) (scanner m y)
  | .many x => .loop m (scanner m x)

def native : Op → Native
  | .skip => .nop
  | .push b => .write b
  | .branch x y => .branch (native x) (native y)
  | .loop p => .loop .discard (native p)
  | .seq p q => .seq (native p) (native q)
  | .drop x => .seq (scanner .discard x) .drain
  | .dup x => .seq (scanner .both x) .drain
  | .swap x y => .seq (.seq (scanner .left x) (scanner .right y)) .drain

@[simp] theorem put_eq (x : Word) (b : Bool) : put (tape x) b = tape (b::x) := Bit.push _ _
@[simp] theorem take_eq (x : Word) (b : Bool) : take (tape (b::x)) = tape x := by
  simp [take,Bit.pop]
@[simp] theorem wait_eq (x : Tape) : wait x = x := by simp [wait]

theorem send_eq (m : Route) (b : Bool) (d l r : Word) :
    send m b (mount ⟨b::d,l,r⟩) = mount (route m [b] ⟨d,l,r⟩) := by
  cases m <;> simp [send,mount,route]

theorem scan_steps {m x s t k} (h : Scan m x s t k) :
    Steps (scanner m x) (mount s) (mount t) (2*k) := by
  induction h with
  | unit => exact .nop _
  | bit =>
    rw [← send_eq]
    exact .read _ rfl
  | seq _ _ a b => rw [Nat.mul_add]; exact .seq a b
  | nil =>
    rw [← send_eq]
    exact .stop rfl
  | cons _ _ a b =>
    rw [← send_eq] at a
    rw [Nat.mul_add,Nat.mul_add]
    exact .loop rfl a b

theorem rewind_steps {s t k} (h : Rewind s t k) :
    Steps .drain (mount s) (mount t) (2*k) := by
  induction h with
  | done => exact .blank rfl rfl
  | @left d b l r u k _ ih =>
    rw [Nat.mul_add]
    apply Steps.left (b := b) rfl
    simpa [mount] using ih
  | @right d b r u k _ ih =>
    rw [Nat.mul_add]
    apply Steps.right (b := b) rfl rfl
    simpa [mount] using ih

theorem execute_steps {p d e k} (h : Execute p d e k) :
    Steps (native p) (start d) (start e) k := by
  induction h with
  | skip => exact .nop _
  | push b d =>
    simpa [start,mount,emit,native] using Steps.write b (start d)
  | seq _ _ a b => exact .seq a b
  | @branch p q b d e l _ a =>
    apply Steps.branch (b := b) rfl
    cases b <;> simpa [send,start,mount] using a
  | @stop p d =>
    simpa [native,send,start,mount] using
      (Steps.stop (m := .discard) (p := native p) (s := start (false::d)) rfl)
  | loop _ _ a b =>
    apply Steps.loop rfl _ b
    simpa [send,start,mount] using a
  | drop a b | dup a b =>
    rw [Nat.mul_add]
    exact .seq (scan_steps a) (rewind_steps b)
  | swap a b c =>
    rw [Nat.mul_add,Nat.mul_add]
    exact .seq (.seq (scan_steps a) (scan_steps b)) (rewind_steps c)

end RealRAM.Wire
