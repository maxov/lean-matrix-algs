import Algorithms.Graph.FairFlow.RawHierarchy

/-! Recover refinement pointers from the persistent header. The
traversal depth encodes the number of transitions exactly. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Registers
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n p a b w : ℕ} {s : Data real 25}

def locateRows : Block :=
  .seq (.op (.const 0 (.word 0))) <| .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.load 2 0)) <| .seq (.op (.load 12 1)) <|
  .seq (.op (.const 6 (.word 2))) <| .seq (.op (.alu .wordSub 12 ![12,6])) <|
  .seq (.op (.load 12 12)) <| .seq (.op (.const 7 (.word 72))) <|
  .seq (.op (.alu .wordDiv 12 ![12,7])) <| .seq (.op (.load 6 6))
    (.op (.alu .wordAdd 6 ![6,2]))

def finishRows : Block := .seq locateRows (.seq Refinement.position Refinement.scan)

theorem Locations.locate (h : Locations n a p s) (dep : s.mem (a-2) = .inl (depth b))
    (low : 3 ≤ a) (le : a ≤ p) (pos : 0 < b)
    (fit : depth b < 2^w) (room : p+n < 2^w) :
    ∃ d : D, Exec w locateRows (view (localReg 1) s) d 11 ∧
      Kernel.Bounds d n ∧ d.regs 0 = .inl 0 ∧ d.regs 12 = .inl b ∧
      d.regs 6 = .inl (p+n) ∧ d.mem = s.mem := by
  have wide : 72 < 2^w := by unfold depth at fit; omega
  unfold locateRows
  refine ⟨_,thenDo 10 (exec_word (Nat.two_pow_pos _)) <|
    thenDo 9 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 8 (exec_read (a := 0) (v := .inl n) rfl ?_ (Nat.two_pow_pos _)
      (decide_eq_true (by omega : n < 2^w))) <|
    thenDo 7 (exec_read (a := 1) (v := .inl a) rfl ?_ (by omega)
      (decide_eq_true (by omega : a < 2^w))) <|
    thenDo 6 (exec_word (by omega : 2 < 2^w)) <|
    thenDo 5 (exec_wordSub (i := a) (j := 2) rfl rfl (by omega) (by omega)) <|
    thenDo 4 (exec_read (a := a-2) (v := .inl (depth b)) rfl ?_ (by omega)
      (decide_eq_true fit)) <|
    thenDo 3 (exec_word wide) <|
    thenDo 2 (exec_wordDiv (i := depth b) (j := 72) rfl rfl fit wide (by decide)) <|
    thenDo 1 (exec_read (a := 2) (v := .inl p) rfl ?_ (by omega)
      (decide_eq_true (by omega : p < 2^w)))
      (exec_wordAdd (u := p) (v := n) rfl rfl room),⟨rfl,rfl⟩,rfl,?_,rfl,rfl⟩
  all_goals
    first | exact h.size | exact h.dir | exact dep | exact h.table | exact congrArg Sum.inl (Nat.mul_div_cancel_left b (by decide : 0 < 72))

theorem Locations.refine {V : Type} (e : V ≃ Fin n) (ps : List (V → V))
    (h : Locations n a p s) (dep : s.mem (a-2) = .inl (depth b))
    (input : OutputsSlice s.mem (p+n) ((id::ps).flatMap (Refinement.row e)))
    (len : ps.length = b) (low : 3 ≤ a) (le : a ≤ p) (pos : 0 < b)
    (fit : depth b < 2^w) (room : p+n+b*n+n+n*n < 2^w) :
    ∃ t, ExecWithin w (rename (localReg 1) finishRows) s t (b*(n*24+12)+16) ∧
      t.regs 6 = .inl (p+n) ∧ OutputsSlice t.mem (p+n) ((concreteLevels e id ps).flatMap (Refinement.row e)) ∧
      ∀ j, j < p+n ∨ p+n+b*n+n+n*n ≤ j → t.mem j = s.mem j := by
  subst b
  obtain ⟨d,read,head,zero,num,ptr,mem⟩ := h.locate dep low le pos fit (by omega)
  obtain ⟨u,init,cur,same⟩ := Refinement.position_spec head zero num ptr
    (by unfold depth at fit; omega : ps.length < 2^w) (by omega)
  obtain ⟨v,scan,done,out,fr⟩ := Refinement.scan_frame e (by omega : n < 2^w) room id ps cur
    le_rfl (by rw [same,mem]; exact input)
  obtain ⟨t,go,eq,_⟩ := invokeWithin (x := s) (Nat.le_add_right 24 1)
    (read.within.seq (init.within.seq scan))
  change view (localReg 1) t = v at eq
  subst v
  exact ⟨t,go.mono (by omega),done.here,out,fun j hj =>
    (fr j (by omega) (by omega)).trans ((congrFun same j).trans (congrFun mem j))⟩

end GraphAlgorithms.Congestion.Network.Traversal
