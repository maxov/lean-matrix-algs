import Algorithms.Laplacian.Resistance.Solve

/-! End-to-end deterministic consumer of a supplied factor and sign tape.
Register 7 addresses the factor, register 16 contains the solve precision
and register 0 contains zero. Rows and all other pointers are read or
computed by the program. The score scan may reclaim the factor cells. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance
open MatrixAlgorithms MatrixAlgorithms.SparseFactor
open Elim Elim.Accelerated RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m r w q d Y : ℕ} {G : Graph n m} {s : BatchState} {ε W : ℝ}
    {F : Raw n n} {z : Store (n+1)} {σ : Fin r → Fin m → Bool}

private def save : BatchCode :=
  .seq (.op (.copy 30 7)) (.op (.copy 31 16))

private def restore : BatchCode :=
  .seq (.op (.copy 7 30)) <| .seq (.op (.copy 16 31)) <|
  .seq (.op (.load 21 7)) <| .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.alu .wordAdd 21 ![21,7])) (.op (.alu .wordAdd 21 ![21,1]))

private theorem restore_spec {p : ℕ}
    (zero : s.regs 0 = .inl 0) (addr : s.regs 30 = .inl q) (prec : s.regs 31 = .inl d)
    (base : s.regs 23 = .inl p)
    (factor : OutputsSlice s.mem q (Operator.cellsEnc.encode (SparseFactor.cells F.ops F.pivot)))
    (fit : d < 2^w) (room : endFactor q n F.ops.length < 2^w) :
    ∃ t, Exec w restore s t 6 ∧ Call d p q (endFactor q n F.ops.length) t ∧ t.mem = s.mem := by
  rw [Operator.cells_encode,SparseFactor.cells_length,outputsSlice_cons] at factor
  unfold endFactor at room
  refine ⟨_,thenDo 5 (exec_copy addr (by omega)) <|
    thenDo 4 (exec_copy (n := d) (by exact prec) fit) <|
    thenDo 3 (exec_read (a := q) (v := .inl (3*F.ops.length+n+4)) rfl factor.1
      (by omega) (decide_eq_true (by omega))) <|
    thenDo 2 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 1 (exec_wordAdd (u := 3*F.ops.length+n+4) (v := q) rfl rfl (by omega))
      (exec_wordAdd (u := 3*F.ops.length+n+4+q) (v := 1) rfl rfl (by omega)),
    ⟨zero,rfl,rfl,?_,base⟩,rfl⟩
  rw [show endFactor q n F.ops.length = 3*F.ops.length+n+4+q+1 by unfold endFactor; omega]
  rfl

def stage : BatchCode :=
  .seq save <| .seq (Registers.rename (Registers.initial (by decide : 24 ≤ 32)) batch) restore

structure Supplied (G : Graph n m) (F : Raw n n) (d : ℕ) (ε : ℝ)
    (σ : Fin r → Fin m → Bool) (q : ℕ) (s : BatchState) : Prop where
  zero : s.regs 0 = .inl 0
  addr : s.regs 7 = .inl q
  prec : s.regs 16 = .inl d
  data : OutputsSlice s.mem 0 (batchInput G ε r)
  tape : ∀ i : Fin r, BitRow (low s) (tapeBase m+i.val*m) (σ i)
  factor : OutputsSlice s.mem q (Operator.cellsEnc.encode (SparseFactor.cells F.ops F.pivot))
  gap : batchEnd n m r ≤ q

private theorem stage_spec (h : Supplied G F d ε σ q s)
    (he : 0 < ε) (ratio : ∀ e, G.weight e ≤ W * G.unitWeight)
    (hr : r < 2^w) (fit : 9*(d+1)+16 < 2^w) (precision : prepareBits W ε + 1 < 2^w)
    (room : endFactor q n F.ops.length + 1 + 4*n < 2^w) :
    let p := batchBase m r
    let u := endFactor q n F.ops.length
    ∃ t, ExecWithin w stage s t (batchCost n m r W ε+8) ∧
      Call d p q u t ∧ OutputsSlice t.mem 0 (scaledInput G) ∧
      OutputsSlice t.mem q (Operator.cellsEnc.encode (SparseFactor.cells F.ops F.pivot)) ∧
      Dense.Stored (low t) p (batchResult G ε σ) ∧
      Room n m r d p q u w F.ops.length ∧ ∀ j, batchEnd n m r ≤ j → t.mem j = s.mem j := by
  have gap := h.gap
  have bound := room
  unfold endFactor at bound
  let a := (s.set 30 (.inl q)).set 31 (.inl d)
  have keep : Exec w save s a 2 := thenDo 1 (exec_copy h.addr (by omega))
    (exec_copy (n := d) (by exact h.prec) (by omega))
  obtain ⟨v,run,writes,⟨p,ptr,_,_,mat,_⟩,ret,zero,prepared⟩ := batch_spec (s := low a)
    he ratio h.zero h.data h.tape hr (by omega) (by omega) precision
  rw [ret,Sum.inl.injEq] at ptr
  subst p
  obtain ⟨b,call,eq,saved⟩ := Registers.invokeWithin (x := a) (by decide : 24 ≤ 32) run
  subst v
  have frame (j) (hj : batchEnd n m r ≤ j) : b.mem j = s.mem j :=
    (WritesIn.frame writes run).mem j (by simp [hj])
  have factor : OutputsSlice b.mem q (Operator.cellsEnc.encode (SparseFactor.cells F.ops F.pivot)) :=
    Record.keepSlice h.factor (fun j lo _ => frame j (gap.trans lo))
  obtain ⟨t,last,pos,mem⟩ := restore_spec (s := b) zero (saved 30 (by decide))
    (saved 31 (by decide)) ret factor (by omega : d < 2^w) (by omega)
  have graph : OutputsSlice b.mem 0 (scaledInput G) :=
    (splitCells (l := scaledInput G) (t := vectorEnc.encode (List.ofFn (coefficients G ε)))
      prepared).1
  have input : Dense.Stored (low t) (batchBase m r) (batchResult G ε σ) :=
    Dense.table_slice.mp (show OutputsSlice t.mem _ _ from mem.symm ▸ mat)
  refine ⟨_,(keep.within.seq (call.seq last.within)).mono (by omega),pos,mem.symm ▸ graph,
    mem.symm ▸ factor,input,⟨?_,le_rfl,.inr gap,?_,room,hr,fit⟩,
    fun j hj => (congrFun mem _).trans (frame j hj)⟩
  · unfold batchBase tapeBase COO.width COO.height COO.weights COO.columns
    omega
  unfold batchEnd at gap
  unfold endFactor
  omega

def sketch : BatchCode := .seq stage live
def sketchScores : BatchCode := .seq stage solveScores

def sketchCost (n m r z Y : ℕ) (W ε : ℝ) :=
  batchCost n m r W ε+8 + tableCost n m r z (bits m Y)

def sketchScoresCost (n m r z Y : ℕ) (W ε : ℝ) :=
  sketchCost n m r z Y W ε + (m*(12*r+21)+23)

theorem sketch_spec (rep : Incidence.Machine.Represents z F)
    (h : Supplied G F (bits m Y) ε σ q s)
    (he : 0 < ε) (ratio : ∀ e, G.weight e ≤ W * G.unitWeight)
    (hr : r < 2^w) (fit : 9*(bits m Y+1)+16 < 2^w) (precision : prepareBits W ε + 1 < 2^w)
    (room : endFactor q n F.ops.length + 1 + 4*n < 2^w) :
    ∃ t, ExecWithin w sketch s t (sketchCost n m r z.draws Y W ε) ∧
      Solved G (potentials G z Y ε σ) (batchBase m r) t ∧
      ∀ j, batchEnd n m r ≤ j →
        (j < endFactor q n F.ops.length ∨ endFactor q n F.ops.length+(1+4*n) ≤ j) →
        t.mem j = s.mem j := by
  obtain ⟨a,start,call,graph,factor,rhs,space,rest⟩ := stage_spec h he ratio hr fit precision room
  obtain ⟨t,run,out,frame⟩ := solve_spec rep call graph factor rhs
    (by unfold batchBase tapeBase; omega) space
  exact ⟨_,start.seq run,out,fun j hj hu => (frame j (.inr hj) hu).trans (rest j hj)⟩

theorem sketchScores_spec (rep : Incidence.Machine.Represents z F)
    (h : Supplied G F (bits m Y) ε σ q s)
    (he : 0 < ε) (ratio : ∀ e, G.weight e ≤ W * G.unitWeight)
    (hr : r < 2^w) (fit : 9*(bits m Y+1)+16 < 2^w) (precision : prepareBits W ε + 1 < 2^w)
    (room : endFactor q n F.ops.length + 1 + 4*n < 2^w) (last : batchEnd n m r+1+m < 2^w) :
    ∃ t, ExecWithin w sketchScores s t (sketchScoresCost n m r z.draws Y W ε) ∧
      Scored G (potentials G z Y ε σ) (batchEnd n m r) w t ∧
      ∀ j, batchEnd n m r+(m+1) ≤ j →
        (j < endFactor q n F.ops.length ∨ endFactor q n F.ops.length+(1+4*n) ≤ j) →
        t.mem j = s.mem j := by
  obtain ⟨a,start,call,graph,factor,rhs,space,rest⟩ := stage_spec h he ratio hr fit precision room
  obtain ⟨t,run,out,frame⟩ := solveScores_spec rep call graph factor rhs
    (by unfold batchBase tapeBase; omega) space last
  refine ⟨_,(start.seq run).mono ?_,out,fun j hj hu =>
    (frame j (.inr hj) hu).trans (rest j (by omega))⟩
  unfold sketchScoresCost sketchCost solveScoresCost
  omega

end GraphAlgorithms.Graph.Resistance
