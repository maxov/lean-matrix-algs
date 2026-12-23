import Algorithms.Matrix.Vector.Dot
import Algorithms.Matrix.Vector.Addresses

/-! Subtract the arithmetic mean in place. Guarded division also
covers the empty vector and the output never touches adjacent slices. -/
noncomputable section
namespace MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {n w p : ℕ} {s : D} {x : Vec n}

def subtractMean : Block :=
  .seq Kernel.sum <| .seq (.op (.alu .toField 9 ![2])) <|
  .seq (checkedDiv 11 9 10) <| .seq (.op (.alu .neg 7 ![11]))
    (update (.seq (loadAt 8 10 4 3) (.op (.alu .add 8 ![8,7]))))

theorem subtractMean_spec (h : Bounds s n) (addr : s.regs 4 = .inl p)
    (input : Holds s p x) (fit : p+n < 2^w) :
    ∃ t, ExecWithin w subtractMean s t (14*n+13) ∧
      Holds t p (fun i => x i - (∑ j, x j) / n) ∧ Outside s t p n := by
  obtain ⟨d,run,total,keep,mem⟩ := sum_spec h addr (by omega : n < 2^w) fit.le input
  have cast := exec_toField (dst := 9) ((keep 2 (by decide)).trans h.len) (by omega : n < 2^w)
  obtain ⟨e,div,mean,_,frame⟩ := checkedDiv_spec (s := d.set 9 (.inr n))
    (a := 11) (b := 9) (flag := 10) (x := ∑ i, x i) (y := n) w total rfl (by decide) (by decide)
  let f := e.set 7 (.inr (-((∑ i, x i)/(n:ℝ))))
  have same : f.mem = s.mem := frame.mem_eq.trans mem
  have head : Bounds f n := ⟨(frame.reg 1 (by decide)).trans ((keep 1 (by decide)).trans h.one),
    (frame.reg 2 (by decide)).trans ((keep 2 (by decide)).trans h.len)⟩
  have dest : f.regs 4 = .inl p :=
    (frame.reg 4 (by decide)).trans ((keep 4 (by decide)).trans addr)
  obtain ⟨t,r,_,val,_,rest⟩ := update_spec (element := .seq (loadAt 8 10 4 3)
    (.op (.alu .add 8 ![8,7]))) (v := fun i => x i - (∑ j, x j) / n) (b := 3)
    head dest (by omega : n < 2^w) fit.le rfl (by
      intro i g hg
      have ld := exec_loadFieldAt (dst := 8) (tmp := 10) ((hg.keep 4 (by decide)).trans dest)
        hg.idx (by omega : p+i.val < 2^w)
        ((hg.rest _ (by omega)).trans ((congrFun same _).trans (input i)))
      refine ⟨_,ld.seq (exec_add (x := x i) (y := -((∑ i, x i)/(n:ℝ))) rfl
        (by exact hg.keep 7 (by decide))),by simp [Data.set,sub_eq_add_neg],
        hg.idx,?_,rfl⟩
      intro j hj
      obtain ⟨_,a,_,b,_⟩ := protected_ne hj
      simp [Data.set,a,b])
  exact ⟨_,(run.seq (cast.seq (div.seq ((exec_neg mean).seq r))).within).mono (by omega),val,
    fun i hi => (rest _ hi).trans (congrFun same _)⟩

def centerAt (n p : ℕ) : Block := .seq (unaryArgs n p p) subtractMean

theorem centerAt_spec (one : 1 < 2^w) (fit : p+n < 2^w) (input : Holds s p x) :
    ∃ t, ExecWithin w (centerAt n p) s t (14*n+17) ∧
      Holds t p (fun i => x i - (∑ j, x j) / n) ∧ Outside s t p n := by
  obtain ⟨d,init,h,_,dst,mem⟩ := unaryArgs_spec one fit fit s
  obtain ⟨t,run,out,rest⟩ := subtractMean_spec (x := x) h dst
    (fun i => (congrFun mem _).trans (input i)) fit
  exact ⟨t,(init.within.seq run).mono (by omega),out,fun i hi => (rest i hi).trans (congrFun mem i)⟩

end MatrixAlgorithms.Kernel
