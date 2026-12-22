import Algorithms.Graph.Electrical.Power.Loop

namespace GraphAlgorithms.Electrical.Power
open MatrixAlgorithms MatrixAlgorithms.Kernel LapMatrix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section
variable {n m w p j k : ℕ} {s t : D} {G : Graph n m} {x y : Vec n}

def subtractMean : Block :=
  .seq Kernel.sum <| .seq (.op (.alu .toField 9 ![2])) <|
  .seq (checkedDiv 11 9 10) <| .seq (.op (.alu .neg 7 ![11]))
    (update (.seq (loadAt 8 10 4 3) (.op (.alu .add 8 ![8,7]))))

theorem subtractMean_spec (h : Bounds s n) (addr : s.regs 4 = .inl p)
    (input : Holds s p x) (fit : p+n < 2^w) :
    ∃ t, ExecWithin w subtractMean s t (14*n+13) ∧
      Holds t p (center x) ∧ Outside s t p n := by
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
    (.op (.alu .add 8 ![8,7]))) (v := center x) (b := 3)
    head dest (by omega : n < 2^w) fit.le rfl (by
      intro i g hg
      have ld := exec_loadFieldAt (dst := 8) (tmp := 10) ((hg.keep 4 (by decide)).trans dest)
        hg.idx (by omega : p+i.val < 2^w)
        ((hg.rest _ (by omega)).trans ((congrFun same _).trans (input i)))
      refine ⟨_,ld.seq (exec_add (x := x i) (y := -((∑ i, x i)/(n:ℝ))) rfl
        (by exact hg.keep 7 (by decide))),by simp [center,Data.set,sub_eq_add_neg],
        hg.idx,?_,rfl⟩
      intro j hj
      obtain ⟨_,a,_,b,_⟩ := protected_ne hj
      simp [Data.set,a,b])
  exact ⟨_,(run.seq (cast.seq (div.seq ((exec_neg mean).seq r))).within).mono (by omega),val,
    fun i hi => (rest _ hi).trans (congrFun same _)⟩

def start : Block :=
  .seq COO.locate <| .seq (.op (.load 2 14)) <| .seq (.op (.copy 4 12)) <|
    .seq (loadAt 23 10 4 2) subtractMean

theorem start_spec (zero : s.regs 0 = .inl 0) (input : stored G x s)
    (num : s.mem (LapMatrix.stop n m) = .inl k) (fit : k < 2^w)
    (space : LapMatrix.stop n m < 2^w) :
    ∃ t, ExecWithin w start s t (14*n+27) ∧ t.regs 0 = .inl 0 ∧
      t.regs 23 = .inl k ∧ stored G (center x) t := by
  obtain ⟨len,_,dim,rhs⟩ := unpack input
  have wf : COO.width m < 2^w := by unfold LapMatrix.stop at space; omega
  obtain ⟨d,init,h,mem⟩ := COO.locate_spec (z := m) zero len wf
  have nf : n < 2^w := by unfold LapMatrix.stop at space; omega
  have read := exec_read (dst := 2) h.h ((congrFun mem _).trans dim)
    (by unfold COO.width at wf; omega : COO.height m < 2^w) (decide_eq_true nf)
  have ptr := exec_copy (s := d.set 2 (.inl n)) (a := 12) (dst := 4) h.w wf
  have count := exec_loadWordAt (s := (d.set 2 (.inl n)).set 4 (.inl (COO.width m)))
    (base := 4) (index := 2) (tmp := 10) (dst := 23) (a := COO.width m) (i := n)
    rfl rfl space fit ((congrFun mem _).trans num)
  let e := (((d.set 2 (.inl n)).set 4 (.inl (COO.width m))).set 10
    (.inl (LapMatrix.stop n m))).set 23 (.inl k)
  obtain ⟨t,r,out,rest⟩ := subtractMean_spec (x := x) (p := COO.width m) (s := e)
    ⟨h.one,rfl⟩ rfl (fun i => (congrFun mem _).trans (rhs i)) space
  have same (i : Reg) (ok : subtractMean.ops.all (fun o => decide (Frame.destination o ≠ some i))) :=
    Frame.reg_of_untouched r i (fun o ho => of_decide_eq_true (List.all_eq_true.mp ok o ho))
  exact ⟨_,(init.within.seq (read.within.seq (ptr.within.seq (count.within.seq r)))).mono (by omega),
    (same 0 (by decide)).trans h.zero,same 23 (by decide),
    replace_rhs input (fun j hj => (rest _ hj).trans (congrFun mem _)) out⟩

def prepare : Block :=
  .seq start <| .seq Direct.setup <| .seq (.op (.const 22 (.word 0))) (.op (.const 21 (.word 0)))

theorem prepare_spec (zero : s.regs 0 = .inl 0) (input : stored G x s)
    (num : s.mem (LapMatrix.stop n m) = .inl k) (fit : k < 2^w)
    (space : dense.extent n m < 2^w) :
    ∃ t, ExecWithin w prepare s t (14*n+29+dense.setupCost n m) ∧ Live G (center x) k 0 0 t := by
  have room : LapMatrix.stop n m < 2^w := by
    change mass (Direct.ret n m) n m+1+n*n < 2^w at space
    unfold mass flow Direct.ret at space
    omega
  obtain ⟨d,r,z,l,input'⟩ := start_spec zero input num fit room
  obtain ⟨e,setup,z',stored',ready⟩ := Direct.setup_spec z input' space
  have len := (Elimination.keeps setup 23 (by decide)).trans l
  rw [show 14*n+29+dense.setupCost n m = 14*n+27+(Direct.setupCost n m+(1+1)) by
    change 14*n+29+Direct.setupCost n m = _; omega]
  exact ⟨_,r.seq (setup.seq ((exec_word (Nat.two_pow_pos w)).seq
    (exec_word (Nat.two_pow_pos w)))).within,⟨z',stored',ready,len,rfl,rfl⟩⟩

end
end GraphAlgorithms.Electrical.Power
