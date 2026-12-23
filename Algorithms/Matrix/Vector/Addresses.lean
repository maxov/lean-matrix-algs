import Algorithms.Matrix.Vector.Reciprocal
import Algorithms.Machine.Algebraic.Literal

/-! Vector calls with fixed source and destination addresses.
Outputs may replace the input or use a separate allocation. -/
noncomputable section
namespace MatrixAlgorithms.Kernel
open RAMLib RAMLib.Algebraic Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n p v w : ℕ} {s : D} {x : Vec n}

def unaryArgs (n v p : ℕ) : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.const 2 (.word n))) <|
  .seq (.op (.const 12 (.word v))) (.op (.const 4 (.word p)))

theorem unaryArgs_spec (one : 1 < 2^w) (src : v+n < 2^w) (dst : p+n < 2^w) (s : D) :
    ∃ d, Exec w (unaryArgs n v p) s d 4 ∧ Bounds d n ∧ d.regs 12 = .inl v ∧
      d.regs 4 = .inl p ∧ d.mem = s.mem :=
  ⟨_,thenDo 3 (exec_word one) <| thenDo 2 (exec_word (by omega : n < 2^w)) <|
    thenDo 1 (exec_word (by omega : v < 2^w)) (exec_word (by omega : p < 2^w)),
    ⟨rfl,rfl⟩,rfl,rfl,rfl⟩

def invertInto (n v p : ℕ) : Block := .seq (unaryArgs n v p) (reciprocal 12)

theorem invertInto_spec (data : Holds s v x) (one : 1 < 2^w)
    (src : v+n < 2^w) (dst : p+n < 2^w) (safe : v+n ≤ p ∨ p ≤ v) :
    ∃ t, Exec w (invertInto n v p) s t (12*n+7) ∧
      Holds t p (fun i => (x i)⁻¹) ∧ Outside s t p n := by
  obtain ⟨d,init,h,a,b,mem⟩ := unaryArgs_spec one src dst s
  obtain ⟨t,go,_,out,_,fr⟩ := reciprocal_spec (x := x) h b a (by decide)
    (by omega) dst.le src.le safe (fun i => (congrFun mem _).trans (data i))
  simp only [one_div] at out
  rw [show 12*n+7 = 4+(1+(n*12+2)) by omega]
  exact ⟨_,init.seq go,out,fun j hj => (fr j hj).trans (congrFun mem j)⟩

def scaleInto (n v p : ℕ) (c : ℚ) : Block :=
  .seq (unaryArgs n v p) <| .seq (.op (.const 7 (.rational c))) (scaleAt 12)

theorem scaleInto_spec (data : Holds s v x) (one : 1 < 2^w)
    (src : v+n < 2^w) (dst : p+n < 2^w) (safe : v+n ≤ p ∨ p ≤ v) (c : ℚ) :
    ∃ t, Exec w (scaleInto n v p c) s t (8*n+8) ∧
      Holds t p ((c:ℝ) • x) ∧ Outside s t p n := by
  obtain ⟨d,init,h,a,b,mem⟩ := unaryArgs_spec one src dst s
  obtain ⟨t,go,_,out,_,fr⟩ := scaleAt_spec (x := x) (s := d.set 7 (.inr (c:ℝ))) (src := 12)
    (p := p) (q := v) (c := (c:ℝ)) ⟨h.one,h.len⟩ b a (by decide) rfl
    (by omega : n < 2^w) dst.le src.le safe (fun i => (congrFun mem _).trans (data i))
  rw [show 8*n+8 = 4+(1+(1+(n*8+2))) by omega]
  exact ⟨_,init.seq ((exec_rational w c).seq go),out,fun j hj => (fr j hj).trans (congrFun mem j)⟩

def fillAt (n p : ℕ) (c : ℚ) : Block :=
  .seq (unaryArgs n p p) <| .seq (.op (.const 7 (.rational c))) (alloc 4 2 5 1 7)

theorem fillAt_spec (s : D) (one : 1 < 2^w) (dst : p+n < 2^w) (c : ℚ) :
    ∃ t, Exec w (fillAt n p c) s t (4*n+8) ∧
      Holds t p (fun _ : Fin n => (c:ℝ)) ∧ Outside s t p n := by
  obtain ⟨d,init,h,_,b,mem⟩ := unaryArgs_spec one dst dst s
  obtain ⟨t,go,_,_,_,out,fr⟩ := alloc_spec (s := d.set 7 (.inr (c:ℝ))) (ptr := 4)
    (len := 2) (one := 1) (limit := 5) (value := 7) (v := .inr (c:ℝ)) b h.len h.one rfl
    dst rfl (by decide) (by decide) (by decide)
  rw [show 4*n+8 = 4+(1+(4*n+3)) by omega]
  exact ⟨_,init.seq ((exec_rational w c).seq go),fun i => out _ i.isLt,
    fun j hj => (fr.mem j (by simp; omega)).trans (congrFun mem j)⟩

end MatrixAlgorithms.Kernel
