import Algorithms.Matrix.Order.Theory.Nonzero
import Algorithms.Matrix.Vector.Fold
import Computation.Algebraic.Equality
import Computation.Algebraic.Select
import Computation.Memory.Scratch

/-! Fold over a resident vector. The nonzero minimum uses zero for
the empty support and needs no out-of-range sentinel. -/
namespace MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

theorem foldVec_spec {w n p b : ℕ} {s : D} {op : Block} {f : ℝ → ℝ → ℝ} {x : Vec n}
    (h : Binary op f b) (head : Bounds s n) (base : s.regs 4 = .inl p)
    (fit : n < 2^w) (room : p+n ≤ 2^w) (data : Holds s p x) :
    ∃ t, Exec w (fold op) s t (n*(b+5)+4) ∧
      t.regs 8 = .inr ((List.ofFn x).foldl f 0) ∧ Keep s t ∧ t.mem = s.mem := by
  have eq : (List.ofFn x).length = n := List.length_ofFn
  obtain ⟨t,run,v,k,m⟩ := fold_spec h (List.ofFn x) (by rw [eq]; exact head)
    base (eq.trans_lt fit) (by omega) (by
      intro i
      rw [List.get_eq_getElem,List.getElem_ofFn]; exact data (i.cast eq))
  rw [eq] at run
  exact ⟨t,run,v,k,m⟩

def chooseNonzero : Block :=
  .seq (.op (.const 10 (.rational 0))) <|
  .seq (replaceIf (.test .eq ![8,10]) 8 9) <|
  .seq (selectField (.test .eq ![9,10]) 10 8 9) (takeMin 8 10)

theorem chooseNonzero_spec : Binary chooseNonzero Order.minNonzero 8 := by
  refine ⟨rfl,?_⟩
  intro w d u v hu hv
  let a := d.set 10 (.inr 0)
  have left : a.regs 8 = .inr u := hu
  have right : a.regs 9 = .inr v := hv
  have zero : a.regs 10 = .inr 0 := rfl
  obtain ⟨m,replace,x,fr⟩ := replaceIf_spec left right (eq_eval w left zero)
  have y := (fr.reg 9 (by decide)).trans right
  obtain ⟨z,select,b,g⟩ := selectField_spec 10 (eq_eval w y ((fr.reg _ (by decide)).trans zero)) x y
  obtain ⟨t,run,out,_⟩ := takeMin_spec w ((g.reg _ (by decide)).trans x) b
  have exec : Exec w chooseNonzero d t 8 := exec_zero.seq (replace.seq (select.seq run))
  refine ⟨t,exec,?_,Frame.scratch exec.within _ (by decide)⟩
  rw [out]
  by_cases hx : u = 0 <;> by_cases hy : v = 0 <;> simp [Order.minNonzero,hx,hy]

open MatrixAlgorithms.Order

def findUnit : Block :=
  .seq (fold chooseNonzero) <| .seq (.op (.const 10 (.rational 0))) <|
    .seq (.op (.const 12 (.rational 1))) (replaceIf (.test .eq ![8,10]) 8 12)

theorem findUnit_spec {w n p : ℕ} {s : D} {x : Vec n}
    (head : Bounds s n) (base : s.regs 4 = .inl p)
    (fit : n < 2^w) (room : p+n ≤ 2^w) (data : Holds s p x) :
    ∃ t, Exec w findUnit s t (n*13+8) ∧ t.regs 8 = .inr (unitFactor (List.ofFn x)) ∧
      Bounds t n ∧ t.regs 4 = .inl p ∧ t.mem = s.mem := by
  obtain ⟨d,run,v,k,mem⟩ := foldVec_spec chooseNonzero_spec head base fit room data
  let e := (d.set 10 (.inr 0)).set 12 (.inr 1)
  have z : e.regs 10 = .inr 0 := rfl
  have o : e.regs 12 = .inr 1 := rfl
  have value : e.regs 8 = .inr ((List.ofFn x).foldl Order.minNonzero 0) := v
  obtain ⟨t,check,out,fr⟩ := replaceIf_spec value o (eq_eval w value z)
  have ex : Exec w findUnit s t (n*13+4+(1+(1+2))) :=
    run.seq (exec_zero.seq (exec_one.seq check))
  exact ⟨t,ex,out,⟨(fr.reg _ (by decide)).trans ((k 1 (by decide)).trans head.one),
    (fr.reg _ (by decide)).trans ((k 2 (by decide)).trans head.len)⟩,
    (fr.reg _ (by decide)).trans ((k 4 (by decide)).trans base),fr.mem_eq.trans mem⟩

def unitScale : Block :=
  .seq findUnit <| .seq (.op (.copy 12 8)) <| .seq (.op (.const 7 (.rational 1))) <|
    .seq (.op (.alu .div 7 ![7,12])) scale

theorem unitScale_spec {w n p : ℕ} {s : D} {x : Vec n}
    (head : Bounds s n) (base : s.regs 4 = .inl p)
    (fit : n < 2^w) (room : p+n ≤ 2^w) (data : Holds s p x) :
    let c := unitFactor (List.ofFn x)
    ∃ t, ExecWithin w unitScale s t (n*21+14) ∧ t.regs 12 = .inr c ∧
      Holds t p (fun i => x i / c) ∧ Outside s t p n ∧ Writes w unitScale s p n := by
  intro c
  obtain ⟨d,run,val,b,ptr,mem⟩ := findUnit_spec head base fit room data
  let e := (d.set 12 (.inr c)).set 7 (.inr 1)
  have inv := exec_div (s := e) (dst := 7) (w := w) (a := 7) (b := 12)
    (x := 1) (y := c) rfl rfl (unitFactor_ne _)
  let u := e.set 7 (.inr (1/c))
  obtain ⟨t,pass,writes,out,keep,fr⟩ := scale_spec (s := u) (x := x) (c := 1/c)
    ⟨b.one,b.len⟩ ptr rfl fit room (fun i => (congrFun mem _).trans (data i))
  refine ⟨t,(run.seq ((exec_realCopy (b := 12) val).seq
    (exec_one.seq (inv.seq pass)))).within.mono (by omega),keep 12 (by decide),?_,
    fun i hi => (fr _ hi).trans (congrFun mem _),?_⟩
  · intro i
    simpa [div_eq_mul_inv,mul_comm] using out i
  exact AtOps.seq run.within (WritesIn.read (by decide)) <|
    AtOps.seq (exec_realCopy (w := w) (b := 12) val).within (WritesIn.read rfl) <|
    AtOps.seq exec_one.within (WritesIn.read rfl) <|
    AtOps.seq inv.within (WritesIn.read rfl) writes

end
end MatrixAlgorithms.Kernel
