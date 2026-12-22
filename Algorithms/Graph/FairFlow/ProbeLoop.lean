import Algorithms.Graph.FairFlow.Exchange

/-! Run the probe until the first cut certificate or until all requested responses have been averaged. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {u v : V} {S : Finset V} {r b : ℝ} {p : V → ℝ}


open RAMLib.Registers RAMLib.Algebraic

def outcome (a : ℕ) (s : Machine) : Finset V ⊕ (E → ℝ) → Prop
  | .inl Z => get s 59 = .inr 1 ∧ Stored a s 25 (COO.flatten (indicator Z))
  | .inr f => get s 59 = .inr 0 ∧ Stored a s 21 (COO.flatten f)

def playProbe : Workspace.Program :=
  .seq init <| .seq (.op (.const (saved 24 (59 : Slot)) (.rational 0)))
    (advancing 40 60 exchangeRound)

def playSpace (G : Network V E) (C : I → Finset V) (a : ℕ) :=
  initTime G C + (1+(1+((64+32*a)+(exchangeTime G C+2))))

theorem playProbe_spec (h : Market G C T w a u v S r b s) (hr : 0 ≤ r) (hb : 0 < b) :
    ∃ t, Clock.Checked w playProbe s t (playTime G C T) (playSpace G C a) ∧
      Band a s t 55 60 20 ∧ outcome a t (G.probe C u v S r b hr T) := by
  obtain ⟨m,run,vec,fr⟩ := init_spec h.toInputs
  let J i t := Band a s t 55 60 20 ∧ Playing G C u v S r b hr T a i t
  have start : J 0 (put (put m 59 0) 60 0) :=
    ⟨((fr.band 55 60).set (by decide) (by decide) _).set (by decide) le_rfl _,
      (get_other _ _ (by decide)).trans (get_put ..),
      (vec.weights.put_field _ _).put_field _ _,(vec.mean.put_field _ _).put_field _ _⟩
  obtain ⟨t,loop,e,done⟩ := checked_advancing (a := a) (n := steps I T)
    (body := exchangeRound) (b := exchangeTime G C) (B := exchangeTime G C)
    40 60 J start (fun _ _ z => (z.1.regs _ (by decide)).trans h.count) (by
      intro i d z lt idx
      obtain ⟨t,j,step,inc,le,next,pos,frame⟩ :=
        exchangeRound_spec (h.keep z.1 (by decide) le_rfl) hr hb z.2 lt idx
      exact ⟨t,j,Clock.Checked.of_within step,inc,le,⟨z.1.trans frame,next⟩,pos,frame.high⟩)
  have reset := exec_zero (s := m) (w := w) (dst := saved 24 (59 : Slot))
  refine ⟨t,(loop.prepend reset.within).prepend run,e,?_⟩
  change outcome a t ((process G C u v S r b hr T (steps I T)).map id Prod.snd)
  rw [Playing] at done
  cases eq : process G C u v S r b hr T (steps I T) with
  | inl Z => rw [eq] at done; exact done.2
  | inr ans => rw [eq] at done; exact ⟨done.1,done.2.mean⟩

end GraphAlgorithms.Congestion.Network.Balance
