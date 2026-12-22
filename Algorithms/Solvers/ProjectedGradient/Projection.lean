import Algorithms.Solvers.ProjectedGradient.Theory
import Algorithms.Matrix.Vector.Scalar
import Algorithms.Matrix.Operator.Payload
import Algorithms.Solvers.Preconditioning.Diagonal

/-! Box projection on live vectors. Two in-place passes consume a stored pair
of bounds. No bound is recomputed and no scratch vector is required. -/
namespace MatrixAlgorithms.Box
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel Operator
noncomputable section

variable {n p q w : ℕ} {s : D} {x : Vec n} (C : Box n)

def cells := vectorEnc.encode (List.ofFn C.lower) ++ vectorEnc.encode (List.ofFn C.upper)

@[simp] theorem length : C.cells.length = n+1+(n+1) := by
  rw [cells,List.length_append,vector_length,vector_length]

theorem injective : Function.Injective (@cells n) := by
  rintro ⟨l,h,o⟩ ⟨l',h',o'⟩ eq
  have same : (vectorEnc.encode (List.ofFn l)).length =
      (vectorEnc.encode (List.ofFn l')).length := by rw [vector_length,vector_length]
  obtain ⟨hl,hh⟩ := List.append_inj eq same
  have e : l = l' := List.ofFn_injective (vectorEnc.injective hl)
  have f : h = h' := List.ofFn_injective (vectorEnc.injective hh)
  subst l' h'
  rfl

/-- The identity preconditioner carries the two persistent bound vectors. -/
abbrev DataShape (m n : ℕ) := PLift (m = n) × Box n

def bounds : Family DataShape :=
  Operator.unit.attach (G := fun _ n => Box n) cells (fun {_ _} => injective) (by intros; rw [length,length])

def projection (cur : Reg) : Block :=
  .seq (point 14 19 cur) <| .seq (.op (.alu .wordAdd 5 ![5,1])) <|
    .seq (update (.seq (pair 4) Scalar.maximum.code)) <|
    .seq (.op (.alu .wordAdd 5 ![5,2])) <| .seq (.op (.alu .wordAdd 5 ![5,1]))
      (update (.seq (pair 4) Scalar.minimum.code))

theorem projection_spec {cur : Reg} (head : Header s n)
    (base : s.regs 19 = .inl p) (dst : s.regs cur = .inl q) (live : Live cur)
    (data : OutputsSlice s.mem p C.cells) (hx : Holds s q x)
    (safe : p+C.cells.length ≤ q ∨ q+n ≤ p)
    (room : p+C.cells.length < 2^w) (fit : q+n < 2^w) :
    ∃ t, ExecWithin w (projection cur) s t (22*n+12) ∧
      Holds t q (C.project x) ∧ Preserves s t ∧ Outside s t q n := by
  rw [length] at safe room
  obtain ⟨lo,hi⟩ := MatrixAlgorithms.split data
  rw [vector_length] at hi
  have low := (vector_slice.mp lo).2
  have high := (vector_slice.mp hi).2
  obtain ⟨d,ptr,h,src,target,_,mem⟩ := point_spec head head.rows base dst
    (by decide) live (by omega : n < 2^w) (by omega) (by omega)
  have next := exec_wordAdd (dst := 5) src h.one (by omega : p+1 < 2^w)
  let l := d.set 5 (.inl (p+1))
  obtain ⟨e,first,_,v,k,rest⟩ := zip_spec (s := l) (x := x) (y := C.lower)
    (lhs := 4) (p := q) (q := p+1) (out := q) Scalar.maximum.correct
    ⟨h.one,h.len⟩ target rfl target (by decide) fit.le (by omega) fit.le (by omega)
    (by omega) (by omega) (fun j => (congrFun mem _).trans (hx j))
    (fun j => (congrFun mem _).trans (low j))
  have len : e.regs 2 = .inl n := (k 2 (by decide)).trans h.len
  have one : e.regs 1 = .inl 1 := (k 1 (by decide)).trans h.one
  have out : e.regs 4 = .inl q := (k 4 (by decide)).trans target
  have addr : e.regs 5 = .inl (p+1) := k 5 (by decide)
  have mid := exec_wordAdd (dst := 5) addr len (by omega : p+1+n < 2^w)
  have top := exec_wordAdd (x := e.set 5 (.inl (p+1+n))) (dst := 5) (a := 5) (b := 1)
    (u := p+1+n) (v := 1) rfl one (by omega : p+1+n+1 < 2^w)
  let u := (e.set 5 (.inl (p+1+n))).set 5 (.inl (p+1+n+1))
  rw [show p+(n+1)+1 = p+1+n+1 by omega] at high
  obtain ⟨t,last,_,result,_,final⟩ := zip_spec (s := u)
    (x := fun j => max (x j) (C.lower j)) (y := C.upper) (lhs := 4) (p := q)
    (q := p+1+n+1) (out := q) Scalar.minimum.correct ⟨one,len⟩ out rfl out
    (by decide) fit.le (by omega) fit.le (by omega) (by omega) (by omega) v
    (fun j => (rest _ (by omega)).trans ((congrFun mem _).trans (high j)))
  have run := (ptr.seq (next.seq (first.seq (mid.seq (top.seq last))))).within
  exact ⟨t,run.mono (by simp only [Scalar.maximum,Scalar.minimum]; omega),
    result,preserves run (show saves (projection cur) from rfl),
    fun j hj => (final j hj).trans ((rest j hj).trans (congrFun mem _))⟩

end
end MatrixAlgorithms.Box
