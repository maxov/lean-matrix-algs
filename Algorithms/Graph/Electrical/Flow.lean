import Algorithms.Graph.Electrical.ShiftedSolver
import Algorithms.Graph.Incidence.Incidence

namespace GraphAlgorithms.Electrical
open MatrixAlgorithms MatrixAlgorithms.Kernel LapMatrix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n m w p : ℕ} {s t : D} {G : Graph n m} {x y : Vec n} {S : Finset (Fin n)}

/-- The voltage is already length-prefixed at p. The result appends
the length-prefixed current and one field cell for the escape mass. -/
def flowSetup : Block :=
  .seq COO.locate <| .seq (.op (.load 14 16)) <| .seq (.op (.copy 15 12)) <|
  .seq (.op (.alu .wordAdd 12 ![16,1])) <| .seq (storeAt 2 17 12 14) <|
  .seq (.op (.alu .wordAdd 4 ![17,1])) (.op (.alu .wordAdd 18 ![4,2]))

structure OutputRegs (n m p : ℕ) (s : D) : Prop where
  one : s.regs 1 = .inl 1
  rows : s.regs 14 = .inl n
  rhs : s.regs 15 = .inl (COO.width m)
  volt : s.regs 12 = .inl (p+1)
  total : s.regs 18 = .inl (mass p n m)
  ret : s.regs 16 = .inl p
  len : s.mem (flow p n) = .inl m

theorem flowSetup_spec (zero : s.regs 0 = .inl 0) (data : stored G x s)
    (voltage : Elimination.Solution y p s) (sep : stop n m ≤ p) (room : mass p n m < 2^w) :
    ∃ t, Exec w flowSetup s t 17 ∧
      Edges.Table G y w 1 (COO.columns m) (COO.weights m) (p+1) (flow p n+1) t ∧
      OutputRegs n m p t ∧ Outside s t (flow p n) 1 := by
  obtain ⟨len,edges,_,_⟩ := unpack data
  have pos : flow p n = p+1+n := rfl
  have off : mass p n m = flow p n+1+m := rfl
  have wf : COO.width m < 2^w := by unfold stop at sep; omega
  have endInput : start true n m ≤ flow p n := sep.trans (by omega)
  obtain ⟨hr,hc,hv,_⟩ := positions true n m
  obtain ⟨d,loc,g,mem⟩ := COO.locate_spec (z := m) zero len wf
  have head := (Frame.saved loc.within 16 (by decide)).trans voltage.ret
  have init : ∃ t, Exec w flowSetup s t 17 ∧
      COO.Pointers t m 1 (COO.columns m) (COO.weights m) (p+1) (flow p n+1) ∧
      OutputRegs n m p t ∧ Outside s t (flow p n) 1 := by
    unfold flowSetup
    refine ⟨_,thenDo 7 loc <| thenDo 6
      (exec_read head ((congrFun mem _).trans voltage.len) (by omega)
        (decide_eq_true (show n < 2^w by omega))) <|
      thenDo 5 (exec_copy (by exact g.w) wf) <|
      thenDo 4 (exec_wordAdd (u := p) (v := 1) (by exact head) (by exact g.one) (by omega)) <|
      thenDo 2 (exec_storeWordAt (a := p+1) (i := n) rfl rfl (by omega) (by decide)
        (by exact g.len) (by omega : m < 2^w)) <|
      thenDo 1 (exec_wordAdd (u := flow p n) (v := 1) rfl (by exact g.one) (by omega))
        (exec_wordAdd (u := flow p n+1) (v := m) rfl (by exact g.len) room),
      ⟨⟨g.one,g.len⟩,g.row,g.col,g.val,rfl,rfl⟩,⟨g.one,rfl,rfl,rfl,rfl,head,?_⟩,?_⟩
    · simp [Data.set,Data.write,flow]
    · intro i hi
      simp [Data.set,Data.write,Function.update_of_ne (show i ≠ p+1+n by omega),mem]
  obtain ⟨t,run,ptr,regs,rest⟩ := init
  exact ⟨_,run,⟨ptr,edges.keep rest (hr.trans endInput) (hc.trans endInput) (hv.trans endInput),
    fun i => (rest _ (by omega)).trans (voltage.data i),by omega,by omega,by omega,
    by omega,by omega⟩,regs,rest⟩

def writeFlow : Block := .seq flowSetup (update (Edges.current 7 5))

theorem writeFlow_spec (zero : s.regs 0 = .inl 0) (data : stored G x s)
    (voltage : Elimination.Solution y p s) (sep : stop n m ≤ p) (room : mass p n m < 2^w) :
    ∃ t, Exec w writeFlow s t (17*m+20) ∧ OutputRegs n m p t ∧
      Holds t (flow p n+1) (G.flux y) ∧ Outside s t (flow p n) (1+m) := by
  obtain ⟨d,init,tab,regs,rest⟩ := flowSetup_spec zero data voltage sep room
  have off : mass p n m = flow p n+1+m := rfl
  have eval : ∃ t, Exec w (update (Edges.current 7 5)) d t (1+(m*17+2)) ∧
      Writes w (update (Edges.current 7 5)) d (flow p n+1) m ∧
      Holds t (flow p n+1) (G.flux y) ∧ Keep d t ∧ Outside d t (flow p n+1) m := by
    apply update_spec (b := 12) tab.ptr.toBounds tab.ptr.dest (by omega) room.le rfl
    intro i e h
    have g := tab.keep h.keep h.rest
    obtain ⟨u,run,_,out⟩ := Edges.current_spec g i h.idx g.ptr.rows g.ptr.cols
      (by decide) (g.edges.row i) (g.edges.col i) g.left g.right
    exact ⟨_,run,out⟩
  obtain ⟨t,run,_,out,keep,frame⟩ := eval
  rw [show 17*m+20 = 17+(1+(m*17+2)) by omega]
  exact ⟨_,init.seq run,⟨(keep 1 (by decide)).trans regs.one,
    (keep 14 (by decide)).trans regs.rows,(keep 15 (by decide)).trans regs.rhs,
    (keep 12 (by decide)).trans regs.volt,(keep 18 (by decide)).trans regs.total,
    (keep 16 (by decide)).trans regs.ret,(frame _ (by omega)).trans regs.len⟩,out,
    fun i hi => (frame _ (by omega)).trans (rest _ (by omega))⟩

end
end GraphAlgorithms.Electrical
