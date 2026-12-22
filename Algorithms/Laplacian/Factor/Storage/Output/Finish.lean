import Algorithms.Laplacian.Factor.Storage.Output.Locate

namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

open MatrixAlgorithms.SparseFactor MatrixAlgorithms.Operator
variable {w n z f B p : ℕ} {s t : D} {l : List (Edit n)} {d : Vec n}
variable {M : ℕ} {x : Arena (n+1) M}

def prepare : Block := .seq target (.seq sources measure)

theorem prepare_spec (h : Header x s) (off : x.tickets = p+1+1)
    (count : s.mem x.factor = .inl z) (cap : z ≤ (n+1)*M) (fit : x.high < 2^w) :
    ∃ t, Exec w prepare s t 24 ∧ Send n x.factor ((n+1)*M) p z t ∧ t.mem = s.mem := by
  obtain ⟨u,run,b,ret,base⟩ := target_spec h off fit
  have f := Frame.scratch run.within {4,7,11} (by decide)
  have hu := h.keep (t := u) (fun j hj =>
    f.reg j ((show ∀ j : Reg, HighReg j → j ∉ ({4,7,11} : Set Reg) by decide) j hj))
  obtain ⟨y,init,len,num,row,col,wt,d⟩ := sources_spec hu b
    ((congrFun f.mem_eq _).trans count) cap fit
  have g := Frame.scratch init.within {2,8,12,13,14,20,21} (by decide)
  have eq := x.layout
  obtain ⟨t,finish,sz⟩ := measure_spec len num (by omega : 3*z+n+4 < 2^w)
  have k := Frame.scratch finish.within {8,16} (by decide)
  exact ⟨_,run.seq (init.seq finish),
    ⟨⟨(k.reg 1 (by decide)).trans ((g.reg 1 (by decide)).trans hu.one),
        (k.reg 2 (by decide)).trans len⟩,
      (k.reg 0 (by decide)).trans ((g.reg 0 (by decide)).trans hu.zero),
      (k.reg 4 (by decide)).trans ((g.reg 4 (by decide)).trans base),
      (k.reg 7 (by decide)).trans ((g.reg 7 (by decide)).trans ret),
      (k.reg 12 (by decide)).trans row,(k.reg 13 (by decide)).trans col,
      (k.reg 20 (by decide)).trans wt,(k.reg 21 (by decide)).trans d,
      (k.reg 14 (by decide)).trans num,sz⟩,k.mem_eq.trans (g.mem_eq.trans f.mem_eq)⟩

def finish : Block := .seq prepare send

structure Represents (z : Store (n+1)) (F : Raw n n) : Prop where
  length : F.ops.length ≤ z.draws
  action : MatrixAlgorithms.SparseFactor.run F.ops =
    MatrixAlgorithms.SparseFactor.run (z.ops.filterMap project)
  pivot : ∀ i, F.pivot i = 2*z.diag i.succ

theorem ready_to_send {a : Store (n+1)} (h : Header x s) (off : x.tickets = p+1+1)
    (packed : Packed ∅ a x.factor ((n+1)*M) s) (cap : a.draws ≤ (n+1)*M)
    (fit : x.high < 2^w) :
    ∃ t, ∃ F : Raw n n, Exec w prepare s t 24 ∧ Represents a F ∧
      Send n x.factor ((n+1)*M) p F.ops.length t ∧ Edits x.factor ((n+1)*M) F.ops t ∧
      Holds t (piv x.factor ((n+1)*M)) F.pivot ∧ t.mem = s.mem := by
  obtain ⟨l,table,sz,action⟩ := packed.ops
  obtain ⟨u,run,ready,mem⟩ := prepare_spec h off table.count (sz.trans cap) fit
  let d : Vec n := fun i => 2*a.diag i.succ
  have mat : Edits x.factor ((n+1)*M) l u :=
    ⟨fun i => (congrFun mem _).trans (table.data.row i),
     fun i => (congrFun mem _).trans (table.data.col i),
     fun i => (congrFun mem _).trans (table.data.weight i)⟩
  have diag : Holds u (piv x.factor ((n+1)*M)) d :=
    fun i => (congrFun mem _).trans (packed.pivot i (by simp))
  exact ⟨_,⟨rfl,l,d⟩,run,⟨sz,action,fun _ => rfl⟩,ready,mat,diag,mem⟩

theorem finish_spec {a : Store (n+1)} (h : Header x s) (off : x.tickets = p+1+1)
    (packed : Packed ∅ a x.factor ((n+1)*M) s) (cap : a.draws ≤ (n+1)*M)
    (fit : x.high < 2^w) :
    ∃ t, ∃ F : Raw n n, ExecWithin w finish s t (21*a.draws+7*n+53) ∧
      Represents a F ∧ OutputsSlice t.mem p (cellsEnc.encode (cells F.ops F.pivot)) ∧
      t.regs 7 = .inl p ∧ t.regs 0 = .inl 0 ∧ (∀ j, j < p → t.mem j = s.mem j) := by
  obtain ⟨u,F,run,ok,ready,mat,diag,mem⟩ := ready_to_send h off packed cap fit
  have eq := x.layout
  have sz := ok.length
  obtain ⟨t,work,out,ret,zero,rest,_⟩ := send_spec ready mat diag (sz.trans cap) (by omega)
    (by omega : piv x.factor ((n+1)*M)+n < 2^w)
  exact ⟨_,F,(run.seq work).within.mono (by omega),ok,
    out,ret,zero,fun j hj => (rest j hj).trans (congrFun mem j)⟩

end
end GraphAlgorithms.Elim.Incidence.Machine
