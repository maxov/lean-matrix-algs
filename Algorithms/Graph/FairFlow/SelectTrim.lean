import Algorithms.Graph.FairFlow.TrimArguments

/-! Use the selection cursor to obtain the survivor count and
save the three words needed to expand the answer after solving. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {a n k p q j z r w h d b : ℕ} {s : D}
variable {V : Type} [Fintype V] [DecidableEq V] {A U W : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V

def resumeCells (z n d : ℕ) : Cells := [.inl z,.inl n,.inl d]

def saveTrim : Block :=
  .seq (.op (.alu .wordSub 20 ![4,13])) <|
  .seq (Algebraic.Record.emit 4 1 [22,2,6]) <| .seq (.op (.copy 19 4)) <|
  .seq (.op (.copy 18 5)) <| .seq (.op (.copy 5 16)) (.op (.copy 9 7))

def selectTrim : Block := .seq openSelection <| .seq (Select.run (some 14)) saveTrim

local notation "base" => trimKeys z A.card

theorem TrimStart.select (start : TrimStart s a q A.card N j z d b)
    (sub : U ⊆ A) (src : OutputsSlice s.mem j (Network.vertices enumV A))
    (mask : OutputsSlice s.mem d (flags A U))
    (dir : a ≤ q) (gap : q+N ≤ j) (lo : j+A.card ≤ d) (low : d+N ≤ z)
    (depth : b+1 < 2^w) (space : base+U.card+3 < 2^w) :
    ∃ t, ExecWithin w selectTrim s t (A.card*11+23) ∧
      ArcInput t q a base (base+U.card+3) N A.card ∧ t.regs 20 = .inl U.card ∧
      t.regs 14 = .inl j ∧ t.regs 15 = .inl z ∧ t.regs 18 = .inl (b+1) ∧
      OutputsSlice t.mem base (Network.vertices enumV U) ∧
      OutputsSlice t.mem (base+U.card) (resumeCells z A.card d) ∧
      Outside s t base (U.card+3) := by
  have card := card_le_univ A
  have bound : z ≤ base := Nat.le_add_right ..
  obtain ⟨u,init,mem,size,table,cap,atMask,idx,zero,dst,keys⟩ :=
    start.openSelection_spec (by omega) low (by omega : 3 < 2^w) (by omega)
  have eq := Frame.saved init.within
  obtain ⟨v,run,endAt,out,fr⟩ := selectVertices sub
    ⟨(eq 1 rfl).trans start.one,(eq 2 rfl).trans start.len⟩ zero idx dst
    ((eq 14 rfl).trans start.src) atMask (by rw [mem]; exact src) (by rw [mem]; exact mask)
    (by omega) (by omega) (by omega : N < 2^w) (by omega)
  have fixed := Frame.saved run
  have reg := Frame.saved (init.within.seq run)
  have count := exec_wordSub (dst := 20) endAt ((fixed 13 rfl).trans keys)
    (by omega : base+U.card < 2^w) (by omega)
  rw [Nat.add_sub_cancel_left] at count
  let g := v.set 20 (.inl U.card)
  have copied : [22,2,6].map g.regs = resumeCells z A.card d := by
    exact congrArg₂ List.cons ((reg 22 rfl).trans start.cap)
      (congrArg₂ List.cons ((reg 2 rfl).trans start.len) (congrArg List.singleton ((fixed 6 rfl).trans atMask)))
  obtain ⟨e,write,last,data,kreg,keep⟩ := Algebraic.Record.emit_spec (s := g) (ptr := 4) (one := 1)
    (p := base+U.card) (w := w) [22,2,6] endAt ((reg 1 rfl).trans start.one)
    (by decide) (by decide) space copied (by simp [resumeCells,Algebraic.Record.Valid,admissible]; omega)
  let t := (((e.set 19 (.inl (base+U.card+3))).set 18 (.inl (b+1))).set 5 (.inl q)).set 9 (.inl a)
  have finish : Exec w saveTrim v t 11 := by
    unfold saveTrim
    exact thenDo 10 count <| write.seq <|
      thenDo 3 (exec_copy last space) <|
      thenDo 2 (exec_copy (n := b+1) (by exact (kreg 5 (by decide)).trans ((reg 5 rfl).trans start.levels)) depth) <|
      thenDo 1 (exec_copy (n := q) (by exact (kreg 16 (by decide)).trans ((fixed 16 rfl).trans table)) (by omega))
        (exec_copy (n := a) (by exact (kreg 7 (by decide)).trans ((reg 7 rfl).trans start.dir)) (by omega))
  have go := init.within.seq (run.seq finish.within)
  have live := Frame.saved go
  have stays := Frame.saved (run.seq finish.within)
  refine ⟨t,go.mono (by omega),⟨(live 0 rfl).trans start.zero,(live 1 rfl).trans start.one,
    (live 2 rfl).trans start.len,rfl,rfl,(stays 12 rfl).trans size,(stays 13 rfl).trans keys,rfl⟩,
    kreg 20 (by decide),(live 14 rfl).trans start.src,(stays 15 rfl).trans cap,rfl,
    Algebraic.Record.keepSlice out ?_,data.slice,?_⟩
  · intro x _ hi
    rw [vertices_length] at hi
    exact keep x (.inl hi)
  intro x hx
  exact (keep x (by simp; omega)).trans ((fr x (by omega)).trans (congrFun mem _))

end GraphAlgorithms.Congestion.Network.Regional
