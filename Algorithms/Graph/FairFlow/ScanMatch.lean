import Algorithms.Graph.FairFlow.ReopenMatch
import Algorithms.Graph.FairFlow.SetFlowInputs
import Algorithms.Graph.FairFlow.WriteForest
import Algorithms.Matrix.Workspace.LocatePage

/-! Starting from the returned flow page, regenerate the ordinary
keys and build the three sparse streams. No spoke index is read. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Network V E}
    {w p q a n m k j z h b o : ℕ} {s : D} {A : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
local notation "ord" => Equiv.symm (Fintype.equivFin E)
local notation "pool" => Incidences.limit a N (Fintype.card E)
local notation "count" => List.length (ordinaryKeys G A)
local notation "pairs" => List.flatMap (recordCells A) (ordinary G A)
open Workspace Extractor
variable [DecidableEq E] {W L C : Finset V} {d : V → ℝ} {y : E → ℝ} {u : ℝ}
local notation "a₀" => leafBase N (pathWidth V)
local notation "a₁" => nodeBase N (pathWidth V)
local notation "W₀" => Extractor.width V E
local notation "L₁" => forestLayout G A
local notation "f" => scaledFlow G A C y u
local notation "supply" => leftMass (W \ C) L d
local notation "target" => masked ((W \ C) \ L) d
local notation "page" => Segment.page (p+3) m 19
local notation "side" => k+A.card+roundRegs.length

def scanMatch (V E : Type) [Fintype V] [Fintype E] (p o : ℕ) (scale : ℚ) : Block :=
  .seq (reopenMatch p) <| .seq (Segment.locate 19 18 7 10 19) <|
  .seq (setFlowInputs (leafBase (Fintype.card V) (pathWidth V))
    (nodeBase (Fintype.card V) (pathWidth V)) (o+65+(initialLayout V E).scratch+17) scale)
    writeForest

theorem ProposalStart.scan (start : ProposalStart s a pool A.card N j side (z+N) b)
    (weights : IndexedWeights G ord a w s)
    (parent : OutputsSlice s.mem j (Network.vertices enumV A))
    (stride : s.regs 6 = .inl m) (depth : b+1 < 2^w)
    (gap : pool+N ≤ j) (lo : j+A.card ≤ z+N)
    (early : z+N+A.card ≤ k) (low : side+A.card ≤ p)
    (small : count ≤ m) (limit : p+3+Segment.space m ≤ o)
    (room : o+65+2^W₀ < 2^w)
    (sub : W ⊆ A) (support : live f ⊆ live (G.induced A).cap)
    (active : OutputsSlice s.mem z (flags A W)) (weight : OutputsSlice s.mem k (Traversal.column A d))
    (split : OutputsSlice s.mem side (flags A L))
    (cut : OutputsSlice s.mem (z+N) (flags A C))
    (flow : OutputsSlice s.mem page ((ordinaryKeys G A).map (fun e => .inr (y e))))
    {scale : ℚ} (scale_eq : (scale : ℝ) = u) :
    ∃ t, ExecWithin w (scanMatch V E p o scale) s t (90*G.regionSize A+81) ∧
      Written (G.induced A) L₁ supply target f (o+65) t ∧
      t.regs 0 = .inl 0 ∧ t.regs 1 = .inl 1 ∧ t.regs 22 = .inl side ∧
      ∀ i, i < p ∨ o+65+2^W₀ ≤ i → t.mem i = s.mem i := by
  obtain ⟨len,leaves,slots⟩ := forest_bounds (G := G) (A := A) (W := W) (C := C)
    (L := L) (d := d) (y := y) (u := u) room
  have pg := Segment.page_bounds (p+3) m 19
  have addr : page = p+3+152+19*m := by norm_num [Segment.page,Workspace.base,← Nat.add_assoc]
  have high : p+3+3*count ≤ page := by omega
  have endAt : page+count ≤ o := by omega
  obtain ⟨v,go,nil,one,ptr,last,size,step,base,num,sidePtr,arcs,safe⟩ :=
    start.reopen weights parent stride (by omega) depth gap lo (by omega) low (by omega)
  obtain ⟨e,locate,src,fr⟩ := Segment.locate_spec (dst := 7) (tmp := 10) 19 base step
    (by decide) (by omega : p+3+Segment.space m ≤ 2^w)
  obtain ⟨t,init,countReg,cur,keys,cutReg,unit,leaf,two,zero,node,three,sc,n,mem⟩ :=
    setFlowInputs_spec (a := a₀) (k := a₁) (o := o+65+(L₁).scratch+17) scale
      ((fr.reg 4 (by decide)).trans last) ((fr.reg 19 (by decide)).trans base)
      ((fr.reg 3 (by decide)).trans ptr) ((fr.reg 12 (by decide)).trans size)
      (by omega) (by omega : p+3+3*count < 2^w) (by omega) (by omega) (by omega) (by omega)
  rw [scale_eq] at sc
  have save := Frame.saved init
  have eq : t.mem = v.mem := mem.trans fr.mem_eq
  have input : FlowColumns G A C y u page (z+N) (p+3) t := by
    refine ⟨(save 1 rfl).trans ((fr.reg 1 (by decide)).trans one),countReg,keys,cutReg,
      (save 7 rfl).trans src,unit,leaf,two,zero,node,three,sc,?_,?_,by rwa [eq]⟩
    · rw [eq]
      exact Algebraic.Record.keepSlice flow (fun i h _ => safe i (by omega))
    rw [eq]
    apply Algebraic.Record.keepSlice cut
    intro i _ hi
    rw [flags,Traversal.column_length] at hi
    exact safe i (by omega)
  have cols {a} {g : V → ℝ} (h : OutputsSlice s.mem a (Traversal.column A g))
      (below : a+A.card ≤ p) : OutputsSlice t.mem a (Traversal.column A g) := by
    rw [eq]
    apply Algebraic.Record.keepSlice h
    intro i _ hi
    rw [Traversal.column_length] at hi
    exact safe i (by omega)
  have sideReg := (save 22 rfl).trans ((fr.reg 22 (by decide)).trans sidePtr)
  obtain ⟨d',run,out,reg,keep⟩ := writeForest_spec input sub support cur
    ((save 21 rfl).trans ((fr.reg 21 (by decide)).trans num)) n sideReg
    (cols active (by omega)) (cols weight (by omega)) (cols split low)
    early (by omega) endAt (by omega) room
  refine ⟨d',(go.seq (locate.within.seq (init.seq run))).mono ?_,out,
    (reg 0 (by decide)).trans ((save 0 rfl).trans ((fr.reg 0 (by decide)).trans nil)),
    (reg 1 (by decide)).trans input.one,(reg 22 (by decide)).trans sideReg,?_⟩
  · have := G.induced_size A
    rw [ordinary_count]
    omega
  intro i hi
  exact (keep i (by omega)).trans ((congrFun eq i).trans (safe i (by omega)))

end GraphAlgorithms.Congestion.Network.Regional
