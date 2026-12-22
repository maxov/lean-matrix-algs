import Algorithms.Graph.Congestion.EngineEmit

/-! The positive-absorption branch. Take the smaller balance, reduce the forest, debit both endpoints, and emit one shipment. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical DynamicForest Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence RAMLib.Algebraic.PathLookup
variable {V E : Type} {w b p h j : ℕ} {G : Network V E}
    {s t u : State} {a : Layout V} {f : E → ℝ} {F : Finset E} {D : V → V → Prop}
    {v x y : V} {i : E} {xs : List V} {es : List E} {q k : ℝ} {idx : Index V}
variable {l : LayoutData V E} {pool : Pool V E} {eng : Engine V E} {o : ℕ}
variable [Fintype V]

def fee (b d j : ℕ) :=
  (2*PathStore.adjustCost b + 88)*d + (Machine.stepCost b + 2)*j

def allowance (b : ℕ) := 2*PathStore.adjustCost b + 100

omit [Fintype V] in
theorem reduction_fee (b d j : ℕ) :
    reduceCost b d j + 17 ≤ allowance b + fee b d j := by
  unfold reduceCost Machine.subtractCost allowance fee
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 2,Nat.add_mul (2*_)]
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

def sendArgs : Code real 64 :=
  .seq (.op (.copy 18 53)) <| .seq (.op (.copy 40 55)) (takeMin 40 56)

theorem Ready.sendArgs (h : Ready G w b l eng idx s o) (ends : Ends l eng x y s) :
    ∃ t, Exec w Extractor.sendArgs s t 4 ∧ Ready G w b l eng idx t o ∧
      Ends l eng x y t ∧ t.regs 18 = .inl (l.id x) ∧
      t.regs 40 = .inr (min (eng.supply x) (eng.sink y)) ∧ t.mem = s.mem := by
  let m := (s.set 18 (.inl (l.id x))).set 40 (.inr (eng.supply x))
  have cp := exec_copy (dst := 18) ends.source (h.space.bound x)
  have mv := exec_realCopy (s := s.set 18 (.inl (l.id x))) (w := w) (a := 55) (b := 40)
    (u := eng.supply x) ends.supply
  obtain ⟨t,run,val,fr⟩ := takeMin_spec w
    (show m.regs 40 = .inr (eng.supply x) by simp [m,Data.set])
    (show m.regs 56 = .inr (eng.sink y) from ends.sink)
  have keep (i : Fin 64) (hi : i ≠ 18) (hj : i ≠ 40) : t.regs i = s.regs i := by
    rw [fr.reg i hj]
    simp [m,Data.set,hi,hj]
  refine ⟨t,cp.seq (mv.seq run),h.regs fr.mem_eq ?_,
    ends.keep (fun i hi hj => keep i (by omega) (by omega)),fr.reg 18 (by decide),val,fr.mem_eq⟩
  intro i hi
  unfold stable reserved at hi
  exact keep i (by omega) (by omega)

def send : Code real 64 := .seq sendArgs (.seq reduce (.seq settle emit))

structure Performed (G : Network V E) (w b : ℕ) (l : LayoutData V E)
    (out : EngineStep V E) (s t : State) (o : ℕ) : Prop where
  ready : Ready G w b l out.next out.next.index t (o + 3*out.transfer.toList.length)
  result : OutputsSlice t.mem o (shipments l out.transfer.toList)
  frame : ∀ j, l.output ≤ j → j < o → t.mem j = s.mem j

variable [Fintype E] [DecidableEq V]

theorem Ready.send (h : Ready G w b l eng idx s o)
    (forest : G.Forest f F) (ok : G.Indexed f F idx D)
    (ends : Ends l eng x y s) (active : eng.active = x::xs) (fit : o+3 < 2^w) (j : ℕ) :
    let out := sendStep eng idx b (Fintype.card V) x y xs j
    ∃ t, ExecWithin w Extractor.send s t
      (allowance b + 1 + fee b out.cuts (out.splices-j)) ∧ Performed G w b l out s t o := by
  let r := subtractPath idx b (Fintype.card V) x (min (eng.supply x) (eng.sink y))
  obtain ⟨u,e,st,bal,src,cap,mem⟩ := h.sendArgs ends
  obtain ⟨m,run,live,amt,reg,fr⟩ := st.reduce forest ok src cap
  obtain ⟨v,update,paid,xp,yp,q,keep⟩ := live.settle
    (bal.keep (fun i hi hj => reg i (by omega) (by omega))) active amt
  obtain ⟨t,wr,ready,data,same⟩ := paid.emit xp yp q fit
  refine ⟨t,(e.within.seq (run.seq (update.seq wr).within)).mono ?_,
    ⟨ready,data,fun i lo hi => (same i hi).trans ((keep i lo).trans
      ((fr i lo).trans (congrFun mem i)))⟩⟩
  change 4+(reduceCost b r.removed.length r.splices + (8+6)) ≤
    allowance b + 1 + fee b r.removed.length (j+r.splices-j)
  rw [Nat.add_sub_cancel_left]
  have := reduction_fee b r.removed.length r.splices
  omega

end GraphAlgorithms.Congestion.Network.Extractor
