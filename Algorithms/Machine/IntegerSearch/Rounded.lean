module
public import Algorithms.Machine.IntegerSearch.Halving
public import Algorithms.Machine.Memory.Scratch
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Nat.Sqrt

/-! Rounded natural arithmetic without a rounding instruction.
Slot 0 is the field input, 3 the result, and 1, 2, 4, 5, 6 scratch.
The square-root variant also increments slot 0. Neither variant uses memory. -/
@[expose] public section
namespace RAMLib.Algebraic.IntegerSearch
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {r w n : ℕ} {s d : Data (ordered K) r} {u : Fin 7 ↪ Fin r} {x : K} {square : Bool}

def init (u : Fin 7 ↪ Fin r) : Code (ordered K) r :=
  .seq (.op (.const (u 1) (.rational 1))) <|
  .seq (.op (.alu .add (u 2) ![u 1,u 1])) <|
  .seq (.op (.const (u 3) (.rational 0))) <| .seq (.op (.const (u 4) (.rational 1)))
    (.op (.const (u 5) (.rational 1)))

omit [IsStrictOrderedRing K] in
theorem init_spec (w : ℕ) (square : Bool) (arg : s.regs (u 0) = .inr x) :
    ∃ d, Exec w (init u) s d 5 ∧ Level u square x 0 d := by
  refine ⟨_,thenDo 4 exec_one <|
    thenDo 3 (exec_add (x := 1) (y := 1) (by simp [Data.set]) (by simp [Data.set])) <|
    thenDo 2 exec_zero (exec_one.seq exec_one),⟨⟨?_,?_,?_⟩,?_,?_,?_⟩⟩ <;>
    simp [Data.set,arg,value,one_add_one_eq_two]

def locate (u : Fin 7 ↪ Fin r) (square : Bool) : Code (ordered K) r :=
  .seq (grow u square) (narrow u square)

theorem locate_spec (w : ℕ) (h : Level u square x 0 s) (cut : Cutoff square x n)
    (pos : 0 < n) :
    ∃ d, Exec w (locate u square) s d (11*Nat.clog 2 n+4) ∧
      d.regs (u 3) = .inr ((n-1 : ℕ) : K) ∧ d.regs (u 1) = .inr 1 := by
  obtain ⟨a,up,level⟩ := grow_spec w cut h
  have range : Bracket u x n (Nat.clog 2 n) a :=
    ⟨level.toFixed,level.power,0,by simpa using level.low,pos,
      by simpa using Nat.le_pow_clog Nat.one_lt_two n⟩
  obtain ⟨d,down,b⟩ := narrow_spec w cut range
  obtain ⟨l,hl,lo,hi⟩ := b.low
  rw [show 11*Nat.clog 2 n+4 = (4*Nat.clog 2 n+2)+(7*Nat.clog 2 n+2) by omega,
    show n-1 = l by simp at hi; omega]
  exact ⟨_,up.seq down,hl,b.one⟩

def ceil (u : Fin 7 ↪ Fin r) : Code (ordered K) r :=
  .seq (init u) <| .branch (.test .lt ![u 3,u 0])
    (.seq (locate u false) (.op (.alu .add (u 3) ![u 3,u 1]))) .skip

def ceilCost (n : ℕ) := if n = 0 then 7 else 11*Nat.clog 2 n+11

theorem ceil_spec [FloorSemiring K] (w : ℕ) (arg : s.regs (u 0) = .inr x) :
    ∃ d, Exec w (ceil u) s d (ceilCost ⌈x⌉₊) ∧ d.regs (u 3) = .inr (⌈x⌉₊ : K) := by
  obtain ⟨a,start,h⟩ := init_spec w false arg
  have test := lt_eval w h.low h.input
  by_cases pos : 0 < ⌈x⌉₊
  · have cut : Cutoff false x ⌈x⌉₊ := fun j => by simp [value,Nat.lt_ceil]
    obtain ⟨d,run,low,one⟩ := locate_spec w h cut pos
    have step := exec_add (w := w) (dst := u 3) low one
    rw [decide_eq_true (Nat.ceil_pos.mp pos)] at test
    rw [ceilCost,ite_eq_right pos.ne',
      show 11*Nat.clog 2 ⌈x⌉₊+11 = 5+((11*Nat.clog 2 ⌈x⌉₊+4+1)+1) by omega]
    refine ⟨_,start.seq (.branch_pos test (run.seq step)),?_⟩
    simp [Data.set,Nat.cast_sub pos]
  · have zero : ⌈x⌉₊ = 0 := by omega
    rw [decide_eq_false (mt Nat.ceil_pos.mpr pos)] at test
    rw [zero,Nat.cast_zero]
    exact ⟨a,start.seq (.branch_neg test .skip),h.low⟩

def sqrt (u : Fin 7 ↪ Fin r) : Code (ordered K) r :=
  .seq (init u) <| .seq (.op (.alu .add (u 0) ![u 0,u 1])) (locate u true)

def sqrtCost (n : ℕ) := 11*Nat.clog 2 (Nat.sqrt n+1)+10

theorem sqrt_spec (w : ℕ) (arg : s.regs (u 0) = .inr (n : K)) :
    ∃ d, Exec w (sqrt u) s d (sqrtCost n) ∧ d.regs (u 3) = .inr (Nat.sqrt n : K) := by
  obtain ⟨a,start,h⟩ := init_spec w true arg
  have step := exec_add (w := w) (dst := u 0) h.input h.one
  have cut : Cutoff true ((n : K)+1) (Nat.sqrt n+1) := by
    intro j
    simp only [value,ite_true,Nat.lt_succ_iff,Nat.le_sqrt]
    exact_mod_cast (show j*j < n+1 ↔ j*j ≤ n from Nat.lt_succ_iff)
  have next : Level u true ((n : K)+1) 0 (a.set (u 0) (.inr ((n : K)+1))) := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩ <;> simp only [Data.set,Function.update_apply,
      h.one,h.two,h.low,h.power,h.check] <;> simp
  obtain ⟨d,run,out,_⟩ := locate_spec w next cut (Nat.succ_pos _)
  rw [sqrtCost,show 11*Nat.clog 2 (Nat.sqrt n+1)+10 = 5+(1+(11*Nat.clog 2 (Nat.sqrt n+1)+4)) by omega]
  exact ⟨_,start.seq (step.seq run),out⟩

omit [IsStrictOrderedRing K] in
theorem ceil_frame {b : ℕ} (run : ExecWithin w (ceil u) s d b) :
    Frame {u 1,u 2,u 3,u 4,u 5,u 6} ∅ s d := by
  apply Frame.scratch run
  simp [ceil,init,locate,grow,widenStep,narrow,halve,probe,replaceIf,Cslib.Program.Code.ops,
    Frame.destination]

omit [IsStrictOrderedRing K] in
theorem sqrt_frame {b : ℕ} (run : ExecWithin w (sqrt u) s d b) :
    Frame {u 0,u 1,u 2,u 3,u 4,u 5,u 6} ∅ s d := by
  apply Frame.scratch run
  simp [sqrt,init,locate,grow,widenStep,narrow,halve,probe,replaceIf,Cslib.Program.Code.ops,
    Frame.destination]

end RAMLib.Algebraic.IntegerSearch
