import Algorithms.Machine.Memory.Scratch
import Algorithms.Matrix.Vector.Addresses
import Algorithms.Matrix.Vector.Pointwise

/-! Apply a binary operation to two resident vectors. A destination can
coincide with either source when the traversal is safe in forward order. -/
noncomputable section
namespace MatrixAlgorithms.Kernel
open RAMLib RAMLib.Algebraic Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n p q r w b : ℕ} {s : D} {x y : Vec n} {op : Block} {f : ℝ → ℝ → ℝ}

def zipAt (n p q r : ℕ) (op : Block) : Block :=
  .seq (unaryArgs n p r) (.seq (.op (.const 5 (.word q))) (update (.seq (pair 12) op)))

theorem zipAt_spec (operate : Binary op f b) (hx : Holds s p x) (hy : Holds s q y)
    (one : 1 < 2^w) (hp : p+n < 2^w) (hq : q+n < 2^w) (room : r+n < 2^w)
    (sx : p+n ≤ r ∨ r ≤ p) (sy : q+n ≤ r ∨ r ≤ q) :
    ∃ t, Exec w (zipAt n p q r op) s t ((9+b)*n+8) ∧
      Holds t r (fun i => f (x i) (y i)) ∧ Outside s t r n := by
  obtain ⟨d,init,head,src,dst,mem⟩ := unaryArgs_spec one hp room s
  obtain ⟨t,run,_,out,_,rest⟩ := zip_spec (s := d.set 5 (.inl q)) (lhs := 12)
    (x := x) (y := y) operate ⟨head.one,head.len⟩ src rfl dst (by decide)
    room.le (by omega) hp.le hq.le sx sy (fun i => (congrFun mem _).trans (hx i))
    (fun i => (congrFun mem _).trans (hy i))
  rw [show (9+b)*n+8 = 4+(1+(1+(n*(4+b+3+2)+2))) by ring]
  exact ⟨t,init.seq ((exec_word (by omega : q < 2^w)).seq run),out,
    fun i hi => (rest i hi).trans (congrFun mem i)⟩

def absoluteRatio (c : ℚ) : Block :=
  .seq (.op (.const 10 (.rational c))) <| .seq (.op (.alu .mul 8 ![10,8])) <|
  .seq (checkedDiv 8 9 10) <| .seq (.op (.alu .neg 10 ![8])) (takeMax 8 10)

theorem absoluteRatio_spec (c : ℚ) : Binary (absoluteRatio c) (fun u v => |c*u/v|) 9 := by
  refine ⟨rfl,?_⟩
  intro w d u v hu hv
  let a := d.set 10 (.inr (c:ℝ))
  let e := a.set 8 (.inr (c*u))
  have mul := exec_mul (s := a) (w := w) (a := 10) (b := 8) (dst := 8) (x := (c:ℝ)) rfl hu
  obtain ⟨t,div,val,_,_⟩ := checkedDiv_spec (s := e) (a := 8) (b := 9) (flag := 10)
    (x := c*u) (y := v) w rfl hv (by decide) (by decide)
  let z := t.set 10 (.inr (-(c*u/v)))
  obtain ⟨y,last,out,_⟩ := takeMax_spec w (show z.regs 8 = .inr (c*u/v) from val)
    (show z.regs 10 = .inr (-(c*u/v)) from rfl)
  have run : Exec w (absoluteRatio c) d y 9 :=
    (exec_rational w c).seq (mul.seq (div.seq ((exec_neg val).seq last)))
  rw [← abs_eq_max_neg] at out
  exact ⟨_,run,out,Frame.scratch run.within _ (by rfl)⟩

end MatrixAlgorithms.Kernel
