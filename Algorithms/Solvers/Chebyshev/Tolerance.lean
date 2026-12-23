import Algorithms.Solvers.Chebyshev.Step
import Algorithms.Solvers.Chebyshev.Theory.Stopping

/-!
# Energy tolerance as a runtime input

The last cell holds the tolerance and becomes part of the image scratch
after loading. The guard compares ε·2·weightᵢ against 2·(M−m)ⁱ. Neither
the step count nor a word-sized upper bound on it is required.
-/
noncomputable section
namespace MatrixAlgorithms.Chebyshev.RAM

open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Operator

structure Problem (F G : Shape) where
  n : ℕ
  a : F n n
  d : G n n
  x : Vec n
  b : Vec n
  lower : ℝ
  upper : ℝ
  ε : ℝ
  positive : 0 < lower
  ordered : lower ≤ upper
  tolerance : 0 < ε

namespace Problem

abbrev Bank := Data real 33
abbrev Code := Cslib.GenericRAM.Code real 33
abbrev prefix29 := Registers.initial (by decide : 29 ≤ 33)
abbrev core : Bank → Machine := Registers.view prefix29

variable {F G : Shape} (A : Family F) (B : Family G) (z : Problem F G)
  {i w : ℕ} {s t : Bank}

/-- The unused word slot in the operator layout is fixed at zero. -/
def raw : Input F G := ⟨z.n,z.a,z.d,z.x,z.b,z.lower,z.upper,0⟩
def count := stopIndex z.positive z.ordered z.tolerance

def encoding : ValueEncoding real (Problem F G) :=
  (encProd (enc A B) encReal).comap (fun z => (z.raw,z.ε)) (by
    rintro ⟨n,a,d,x,b,l,u,ε,_,_,_⟩ ⟨m,e,g,y,f,r,v,δ,_,_,_⟩ h
    simp only [raw,Prod.mk.injEq,Input.mk.injEq] at h
    obtain ⟨⟨rfl,ha,hd,hx,hb,rfl,rfl,_⟩,rfl⟩ := h
    rw [eq_of_heq ha,eq_of_heq hd,eq_of_heq hx,eq_of_heq hb])

structure Active (i w : ℕ) (s : Bank) : Prop where
  state : Snapshot A B z.raw i 0 w (core s)
  tol : s.regs 29 = .inr z.ε
  power : s.regs 30 = .inr (2 * (z.upper-z.lower)^i)
  target : s.regs 31 = .inr (z.ε * (2 * weight z.lower z.upper i))
  span : s.regs 32 = .inr (z.upper-z.lower)

def test : Cond real 33 := .test .lt ![31,30]

theorem test_eval (le : i ≤ z.count) (h : Active A B z i w s) :
    test.eval w s = some (decide (i < z.count)) := by
  refine (lt_eval w h.target h.power).trans ?_
  by_cases hi : i < z.count
  · have bound := before_stop z.positive z.ordered z.tolerance hi
    have yes : z.ε * (2 * weight z.lower z.upper i) < 2 * (z.upper-z.lower)^i := by
      linarith
    simp [yes,hi]
  obtain rfl := le.antisymm (le_of_not_gt hi)
  have bound : (z.upper-z.lower)^z.count ≤ z.ε * weight z.lower z.upper z.count :=
    stopIndex_spec z.positive z.ordered z.tolerance
  have no : ¬ z.ε * (2 * weight z.lower z.upper z.count) < 2 * (z.upper-z.lower)^z.count := by
    linarith
  simp [no]

private theorem core_eq (frame : ∀ j : Fin 33, j.val < 29 → t.regs j = s.regs j)
    (mem : t.mem = s.mem) : core t = core s := by
  have eq : (core t).regs = (core s).regs := funext fun j => frame (prefix29 j) j.isLt
  exact congrArg₂ (Data.mk (M := real)) eq mem

def initTest : Code :=
  .seq (.op (.load 29 21)) <| .seq (.op (.alu .wordSub 32 ![21,1])) <|
  .seq (.op (.load 32 32)) <| .seq (.op (.alu .sub 32 ![32,15])) <|
  .seq (.op (.copy 30 28)) (.op (.alu .mul 31 ![29,28]))

private theorem core_of_run {code : Code} {n : ℕ} (run : Exec w code s t n)
    (check : code.ops.all fun o => (Frame.destination o).any fun j => decide (29 ≤ j.val)) :
    core t = core s := by
  have fr := Frame.scratch run.within {j | 29 ≤ j.val} check
  exact core_eq (fun j hj => fr.reg _ (not_le_of_gt hj)) fr.mem_eq

theorem initTest_spec {p : ℕ} (h : Snapshot A B z.raw 0 0 w (core s))
    (ptr : s.regs 21 = .inl (p+1)) (room : p+1 < 2^w)
    (upper : s.mem p = .inr z.upper) (tol : s.mem (p+1) = .inr z.ε) :
    ∃ t, Exec w initTest s t 6 ∧ Active A B z 0 w t := by
  have two : s.regs 28 = .inr (2:ℝ) := by
    have h2 : s.regs 28 = .inr (2 * weight z.lower z.upper 0) := h.weights.next
    simpa [weight] using h2
  suffices ∃ t, Exec w initTest s t 6 ∧ t.regs 29 = .inr z.ε ∧
      t.regs 30 = .inr (2:ℝ) ∧ t.regs 31 = .inr (z.ε * 2) ∧
      t.regs 32 = .inr (z.upper-z.lower) by
    obtain ⟨t,ex,h29,h30,h31,h32⟩ := this
    exact ⟨t,ex,⟨by rw [core_of_run ex rfl]; exact h,h29,
      by simpa using h30,by simpa [weight] using h31,h32⟩⟩
  unfold initTest
  refine ⟨_,thenDo 5 (exec_read ptr tol room rfl) <|
    thenDo 4 (exec_wordSub (i := p+1) (j := 1) (by exact ptr) (by exact h.fixed.one)
      room (by omega)) <|
    thenDo 3 (exec_read (a := p) (v := .inr z.upper) rfl upper (by omega) rfl) <|
    thenDo 2 (exec_sub (x := z.upper) (y := z.lower) rfl (by exact h.fixed.rate)) <|
    thenDo 1 (exec_realCopy (u := 2) (by exact two))
      (exec_mul (x := z.ε) (y := 2) rfl (by exact two)),rfl,rfl,rfl,rfl⟩

def setup : Code := .seq (Registers.rename prefix29 RAM.setup) initTest

theorem setup_spec (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 ((encoding A B).encode z))
    (room : limit A B z.raw < 2^w) :
    ∃ t, Exec w setup s t (4*z.n+40) ∧ Active A B z 0 w t := by
  change OutputsSlice s.mem 0 ((enc A B).encode z.raw ++ [.inr z.ε]) at stored
  obtain ⟨data,eps⟩ := MatrixAlgorithms.split (s := view (core s)) stored
  rw [zero_add,length,outputsSlice_cons] at eps
  obtain ⟨d,run,start,rest⟩ := RAM.setup_spec A B z.raw (s := core s)
    zero data room (Nat.two_pow_pos w)
  obtain ⟨a,first,eq,_⟩ := Registers.invoke (by decide : 29 ≤ 33) run
  change core a = d at eq
  subst d
  rw [layout] at data
  have hi := (MatrixAlgorithms.split (s := view (core s)) data).2
  rw [zero_add,Preconditioned.length,outputsSlice_cons] at hi
  let p := Preconditioned.extent A B z.raw.problem
  have ptr : a.regs 21 = .inl (p+1) := start.fixed.img
  change p+1+3*z.n < 2^w at room
  change Kernel.Outside _ _ (p+1+z.n+z.n) z.n at rest
  obtain ⟨t,last,ok⟩ := initTest_spec A B z start ptr (by omega)
    ((rest p (by omega)).trans hi.1) ((rest (p+1) (by omega)).trans eps.1)
  rw [show 4*z.n+40 = 4*z.raw.n+34+6 by rfl]
  exact ⟨t,first.seq last,ok⟩

def nextTest : Code :=
  .seq (.op (.alu .mul 30 ![30,32])) (.op (.alu .mul 31 ![29,28]))

private theorem nextTest_spec (h : Snapshot A B z.raw (i+1) 0 w (core s))
    (tol : s.regs 29 = .inr z.ε) (power : s.regs 30 = .inr (2 * (z.upper-z.lower)^i))
    (span : s.regs 32 = .inr (z.upper-z.lower)) :
    ∃ t, Exec w nextTest s t 2 ∧ Active A B z (i+1) w t := by
  let a := s.set 30 (.inr (2 * (z.upper-z.lower)^i * (z.upper-z.lower)))
  let t := a.set 31 (.inr (z.ε * (2 * weight z.lower z.upper (i+1))))
  have run : Exec w nextTest s t 2 :=
    (exec_mul (dst := 30) power span).seq (exec_mul (a := 29) (b := 28) (x := z.ε)
      (y := 2 * weight z.lower z.upper (i+1)) tol h.weights.next)
  exact ⟨t,run,⟨by rw [core_of_run run rfl]; exact h,tol,
    by rw [pow_succ,← mul_assoc]; rfl,rfl,span⟩⟩

def body : Code := .seq (Registers.rename prefix29 (RAM.update A B)) nextTest

theorem body_spec (h : Active A B z i w s) :
    ∃ t, ExecWithin w (body A B) s t (cost A B z.raw i + 32*z.n+43) ∧
      Active A B z (i+1) w t ∧ Frame Set.univ (writable A B z.raw) s t := by
  obtain ⟨d,run,hd,fr⟩ := update_spec A B z.raw h.state
  obtain ⟨a,first,eq,saved⟩ := Registers.invokeWithin (by decide : 29 ≤ 33) run
  change core a = d at eq
  subst d
  obtain ⟨t,last,ok⟩ := nextTest_spec A B z hd ((saved 29 (by decide)).trans h.tol)
    ((saved 30 (by decide)).trans h.power) ((saved 32 (by decide)).trans h.span)
  have mem : (core t).mem = (core a).mem := congrArg Data.mem (core_of_run last rfl)
  exact ⟨t,first.seq last.within,ok,⟨by simp,
    fun j hj => (congrFun mem j).trans (fr.mem j hj)⟩⟩

end Problem
end MatrixAlgorithms.Chebyshev.RAM
