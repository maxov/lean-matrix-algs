import Algorithms.Laplacian.Resistance.Sketch
import Algorithms.Laplacian.Solve.Accelerated.Setup

/-! Place the discrete factorization after the signed-demand table and
any live caller data. The private solver and the batch consumer use the
same memory, with an absolute pointer returned by the private call. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance
open MatrixAlgorithms MatrixAlgorithms.SparseFactor
open Elim Elim.Accelerated Elim.Incidence RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m r w v h q d K Y : ℕ} {G : Graph n m} {s : BatchState}
    {x : Tape n m K} {F : Raw n n}

structure Allocation (n m r K Y h w v : ℕ) : Prop where
  factor : factorRoom n m K w
  gap : batchEnd n m r ≤ h
  large : h+24+2^w+1+4*n < 2^v
  rows : r < 2^v
  count : 9*(bits m Y+1)+16 < 2^v

def Loaded (h : ℕ) (x : Tape n m K) (s : BatchState) :=
  ∀ i, s.mem (poolStart h n m K+i.val) = .inl (Random.binary _ (x i)).val

def connect (d : ℕ) : BatchCode :=
  .seq (.op (.const 0 (.word 0))) <| .seq (.op (.copy 30 3)) <|
  .seq (.op (.const 31 (.word d))) restore

private theorem connect_spec {p : ℕ}
    (ptr : s.regs 3 = .inl q) (base : s.regs 23 = .inl p)
    (factor : OutputsSlice s.mem q (Operator.cellsEnc.encode (SparseFactor.cells F.ops F.pivot)))
    (fit : d < 2^v) (room : endFactor q n F.ops.length < 2^v) :
    ∃ t, Exec v (connect d) s t 9 ∧ Call d p q (endFactor q n F.ops.length) t ∧ t.mem = s.mem := by
  let a := ((s.set 0 (.inl 0)).set 30 (.inl q)).set 31 (.inl d)
  obtain ⟨t,run,out,mem⟩ := restore_spec (s := a) rfl rfl rfl base factor fit room
  exact ⟨_,thenDo 8 (exec_word (Nat.two_pow_pos v)) <|
    thenDo 7 (exec_copy (n := q) (by exact ptr) (by unfold endFactor at room; omega))
      ((exec_word fit).seq run),out,mem⟩

def install (h n m K d : ℕ) : BatchCode :=
  .seq (Registers.rename (Registers.initial (by decide : 7 ≤ 32)) (factorSetup h n m K)) <|
  .seq (Registers.rename (Registers.initial (by decide : 6 ≤ 32)) (factorCode h)) (connect d)

def installCost (n m K : ℕ) := setupCost n m + (factorCost n m K+9)

theorem install_spec (space : Allocation n m r K Y h w v)
    (graph : OutputsSlice s.mem 0 G.cells) (base : s.regs 23 = .inl (batchBase m r))
    (tape : Loaded h x s) (ok : fast n m K (sampled G K x)) :
    ∃ t, ∃ F : Raw n n, ∃ q, ExecWithin v (install h n m K (bits m Y)) s t (installCost n m K) ∧
      Machine.Represents (sampled G K x).1 F ∧
      Call (bits m Y) (batchBase m r) q (endFactor q n F.ops.length) t ∧
      OutputsSlice t.mem q (Operator.cellsEnc.encode (SparseFactor.cells F.ops F.pivot)) ∧
      Room n m r (bits m Y) (batchBase m r) q (endFactor q n F.ops.length) v F.ops.length ∧
      h+24 ≤ q ∧ ∀ j, j < h ∨ h+24+2^w ≤ j → t.mem j = s.mem j := by
  have cap := space.large
  have fit := space.count
  have gap := space.gap
  have graphLen : 3*m+3 ≤ batchBase m r := by
    unfold batchBase tapeBase COO.width COO.height COO.weights COO.columns
    omega
  have wide : h+24+2^w ≤ 2^v := by omega
  unfold batchEnd at gap
  obtain ⟨a,run,input,frame⟩ := factorSetup_spec (s :=
    Registers.view (Registers.initial (by decide : 7 ≤ 32)) s) space.factor wide graph (by omega)
  obtain ⟨b,init,eq,keep⟩ := Registers.invokeWithin (x := s) (by decide : 7 ≤ 32) run
  subst a
  obtain ⟨c,F,q,call,rep,ptr,stored,lo,hi,fr⟩ := factorCode_spec
    (s := Registers.view (Registers.initial (by decide : 6 ≤ 32)) b) space.factor wide input
    (fun i => (frame _ (.inr (Nat.le_add_right ..))).trans (tape i)) ok
  obtain ⟨e,build,eq,save⟩ := Registers.invokeWithin (x := b) (by decide : 6 ≤ 32) call
  subst c
  have addr : e.regs 23 = .inl (batchBase m r) :=
    (save _ (by decide)).trans ((keep _ (by decide)).trans base)
  obtain ⟨t,read,pos,mem⟩ := connect_spec (s := e) ptr addr stored
    (by omega : bits m Y < 2^v) (by omega)
  refine ⟨_,F,q,init.seq (build.seq read.within),rep,pos,mem.symm ▸ stored,
    ⟨graphLen,le_rfl,.inr (by omega),by unfold endFactor; omega,by omega,space.rows,fit⟩,lo,?_⟩
  intro j hj
  have pool := pool_fit G space.factor
  exact (congrFun mem _).trans ((fr j hj).trans (frame j (by unfold poolStart; omega)))

end GraphAlgorithms.Graph.Resistance
