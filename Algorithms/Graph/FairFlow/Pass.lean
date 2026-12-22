import Algorithms.Graph.FairFlow.Turn

/-! Run a complete residual game on a fixed set of matrices. Space is bounded at every instruction and does not depend on the number of rounds. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}

def init : Workspace.Program := .seq (fill 36 38 20) (fill 35 37 21)

theorem init_spec (h : Inputs G C T w a s) :
    ∃ t, ExecWithin w init s t (initTime G C) ∧
      Vectors a t (fun _ : I × Bool => 1) (0 : E → ℝ) ∧ Before a s t 20 := by
  obtain ⟨u,first,wt,e⟩ := fill_spec h.ready h.tests h.one h.isize 20
  have k := h.before (e.before le_rfl) (by decide)
  obtain ⟨t,last,avg,l⟩ := fill_spec k.ready k.edges k.zero h.capacities.size 21
  refine ⟨_,(first.seq last).mono ?_,⟨l.vector wt (by decide),avg⟩,
    (e.before le_rfl).thenWrite l (by decide)⟩
  simp only [initTime,rows,Fintype.card_prod,Fintype.card_bool]
  omega

def state (G : Network V E) (C : I → Finset V) (T : ℕ) (d : V → ℝ) :=
  play (fun z => Sum.inr (α := Empty) (G.downhill (G.prices C z)))
    (fun f => G.readout C (d-G.net f)) blend 0 (rate T)

def Active (G : Network V E) (C : I → Finset V) (T w a : ℕ) (d : V → ℝ) (i : ℕ) (s : Machine) :=
  Inputs G C T w a s ∧ Stored a s 5 (COO.flatten d) ∧
    ∃ y g, state G C T d i = .inr (y,g) ∧ Vectors a s y g

theorem Active.tick (h : Active G C T w a d i s) (v : ℝ) :
    Active G C T w a d i (put s 63 v) := by
  obtain ⟨h,l,y,g,eq,wt,avg⟩ := h
  exact ⟨h.put_field (by decide) _,⟨l.size,l.data⟩,y,g,eq,⟨wt.size,wt.data⟩,⟨avg.size,avg.data⟩⟩

theorem Active.next (h : Active G C T w a d i s) (idx : get s 63 = .inr (i : ℝ)) :
    ∃ t, ExecWithin w turn s t (turnTime G C) ∧ Active G C T w a d (i+1) t ∧
      Before a s t 20 := by
  obtain ⟨h,l,y,g,eq,v⟩ := h
  obtain ⟨t,run,out,fr⟩ := turn_spec h l idx v
  refine ⟨_,run,⟨h.before fr (by decide),fr.vector l (by decide),_,_,?_,out⟩,fr⟩
  unfold state at eq ⊢
  rw [play,eq]

def solve : Workspace.Program := .seq init (counted 40 38 63 turn)

def space (G : Network V E) (C : I → Finset V) (a : ℕ) :=
  initTime G C + (1+((64+32*a)+(turnTime G C+1+2)))

theorem solve_spec (h : Inputs G C T w a s) (demand : Stored a s 5 (COO.flatten d)) :
    ∃ t, Clock.Checked w solve s t (time G C T) (space G C a) ∧
      Inputs G C T w a t ∧ Stored a t 5 (COO.flatten d) ∧
      Stored a t 21 (COO.flatten (G.onePass C T d)) ∧ Reserved a s t 63 20 := by
  obtain ⟨u,start,vec,e⟩ := init_spec h
  have init : Active G C T w a d 0 u :=
    ⟨h.before e (by decide),e.vector demand (by decide),_,_,rfl,vec⟩
  let J i t := Active G C T w a d i t ∧ Reserved a s t 63 20
  obtain ⟨t,run,⟨h',d',y,g,eq,wt,avg⟩,frame⟩ :=
    counted_spec (n := steps I T) (body := turn) (b := turnTime G C) (a := a) (j := 20)
      40 38 63 J ⟨init,e.reserved _⟩ (fun _ _ z => ⟨z.1.1.count,z.1.1.one⟩)
      (fun _ _ z v => ⟨z.1.tick v,z.2.set le_rfl v⟩) (by
        intro i t h _ idx
        obtain ⟨u,run,next,fr⟩ := h.1.next idx
        exact ⟨u,run,⟨next,h.2.trans (fr.reserved _)⟩,fr⟩)
  have done : G.onePass C T d = g := by
    change ((state G C T d (steps I T)).map id Prod.snd).elim Empty.elim id = _
    rw [eq]; rfl
  rw [done]
  exact ⟨_,run.prepend start,h',d',avg,frame⟩

end GraphAlgorithms.Congestion.Network.Balance
