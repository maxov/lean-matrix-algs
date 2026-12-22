import Algorithms.Matrix.Operator.Plan
import Algorithms.Solvers.Preconditioning.Step

/-! A prepared iterative caller can run a plan in either vector buffer.
The temporary capacity word is immediately before the residual. -/
namespace MatrixAlgorithms.Operator.Plan
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

variable {F : Shape} (A : Plan F) {n p q u r w capacity b : ℕ} {s : D}

def enter : Block :=
  .seq (.op (.alu .wordSub 23 ![22,1])) <| .seq (.op (.load 23 23)) <|
  .seq (.op (.alu .wordAdd 23 ![4,23])) (.op (.alu .wordAdd 23 ![23,14]))

def invoke (mat src dst : Reg) : Block :=
  Operator.invoke (.seq enter (.seq A.code (.op (.alu .wordAdd 23 ![22,14])))) 14 mat src dst

theorem invoke_spec {mat src dst : Reg} {a : F n n} {x : Vec n}
    (h : Header s n) (ha : s.regs mat = .inl p)
    (hx : s.regs src = .inl q) (hy : s.regs dst = .inl u)
    (ma : Live mat) (xs : Live src) (yd : Live dst)
    (res : s.regs 22 = .inl (r+1)) (corr : s.regs 23 = .inl (r+1+n))
    (cap : s.mem r = .inl capacity) (enough : A.temp a ≤ capacity)
    (space : Space w n n p q u (A.cells a)) (scratch : u+n+capacity+A.depth ≤ b)
    (room : r+1+n ≤ b) (fit : b < 2^w)
    (data : OutputsSlice s.mem p (A.cells a)) (vec : Holds s q x) :
    ∃ t, ExecWithin w (A.invoke mat src dst) s t (A.cost a x+9) ∧
      Holds t u (A.action a x) ∧ Preserves s t ∧ Outside s t u (b-u) := by
  obtain ⟨pa,xq,len⟩ := space
  obtain ⟨d,start,bounds,src',dst',saved,mem⟩ := point_spec h h.rows hx hy xs yd
    (by omega : n < 2^w) (by omega) (by omega)
  have addr := exec_copy (dst := 7) ((saved _ ma).trans ha) (by omega : p < 2^w)
  let e := d.set 7 (.inl p)
  have hd := h.keep saved
  have res' : e.regs 22 = .inl (r+1) := (saved 22 (by decide)).trans res
  let f := (((e.set 23 (.inl r)).set 23 (.inl capacity)).set 23 (.inl (u+capacity))).set 23
    (.inl (u+capacity+n))
  have shift : Exec w enter e f 4 := by
    unfold enter
    refine thenDo 3 (exec_wordSub (j := 1) res' (by exact hd.one) (by omega) (by omega)) <|
      thenDo 2 (exec_read (a := r) (v := .inl capacity) rfl ((congrFun mem _).trans cap)
        (by omega) (decide_eq_true (show capacity < 2^w by omega))) <|
      thenDo 1 (exec_wordAdd (u := u) (v := capacity) dst' rfl (by omega))
        (exec_wordAdd (u := u+capacity) (v := n) rfl (by exact hd.rows) (by omega))
  have args : Args f n n p q u := ⟨⟨bounds.one,bounds.len⟩,hd.zero,hd.rows,rfl,src',dst'⟩
  have sp : Room w n n p q u (u+capacity+n) (u+capacity+n) b (A.temp a) A.depth (A.cells a) :=
    ⟨⟨pa,xq,len⟩,by omega,le_rfl,by omega,fit⟩
  obtain ⟨t,run,out,keep,frame⟩ := A.correct a (x := x) args rfl sp
    (fun i hi => (congrFun mem _).trans (data i hi)) (fun i => (congrFun mem _).trans (vec i))
  have last := exec_wordAdd (dst := 23) ((keep 22 (by decide)).trans res')
    ((keep 14 (by decide)).trans args.rows) (by omega : r+1+n < 2^w)
  refine ⟨_,(start.within.seq (addr.within.seq (shift.within.seq (run.seq last.within)))).mono
    (by omega),out,?_,fun i hi => (frame i (by omega)).trans (congrFun mem _)⟩
  intro i hi
  by_cases eq : i = 23
  · subst i; exact corr.symm
  have before := (saved.trans (preserves addr.within rfl)) i hi
  refine (Function.update_of_ne eq _ _).trans ((keep i hi).trans ?_)
  simp [f,Data.set,eq]
  exact before

end
end MatrixAlgorithms.Operator.Plan
