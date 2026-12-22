import Algorithms.Graph.FairFlow.Probe

/-! Supply the same probe with a fraction of the current allowance during refinement and the whole allowance at the final stage. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {u v : V} {S : Finset V} {r b : ℝ} {p : V → ℝ}

variable {δ : ℝ} {M L : ℕ}

structure Stage (G : Network V E) (C : I → Finset V) (T w a : ℕ) (u v : V) (S : Finset V)
    (δ : ℝ) (i : ℕ) (s : Machine) : Prop extends Inputs G C T w a s where
  half : get s 41 = .inr (1/2)
  two : get s 42 = .inr 2
  minus : get s 43 = .inr (-1)
  minusTwo : get s 49 = .inr (-2)
  dec : get s 51 = .inr (2*δ)
  amount : get s 52 = .inr (G.allowance i)
  quarter : get s 53 = .inr (1/4)
  ratio : get s 54 = .inr (3/4)
  pairAt : Stored a s 16 (COO.flatten (Network.pair u v 1))
  cutAt : Stored a s 17 (COO.flatten (indicator S))
  size : 4*Fintype.card E+1 ≤ a
  roomV : 4*Fintype.card V+1 ≤ a

theorem Stage.tick (h : Stage G C T w a u v S δ i s) (c : ℝ) :
    Stage G C T w a u v S δ i (put s 63 c) :=
  ⟨h.toInputs.put_field (by decide) _,h.half,h.two,h.minus,h.minusTwo,h.dec,h.amount,
    h.quarter,h.ratio,h.pairAt.put_field _ _,h.cutAt.put_field _ _,h.size,h.roomV⟩

def parameters (j k : Slot) : Workspace.Program :=
  .seq (mulTo 47 51 j) <| .seq (subTo 47 38 47) <| .seq (maxTo 47 37 47) (mulTo 48 52 k)

variable {j k : Slot} {c : ℝ}

theorem parameters_spec (h : Stage G C T w a u v S δ i s)
    (idx : get s j = .inr (i : ℝ)) (frac : get s k = .inr c) (ne : k ≠ 47) :
    ∃ t, ExecWithin w (parameters j k) s t 6 ∧ Band a s t 47 48 18 ∧
      Request G C T w a u v S (target δ i) (G.allowance i*c) t := by
  have a₁ := mulTo_spec w 47 h.dec idx
  have e := ((Before.refl (a := a) s 18).band 47 48).set le_rfl (by decide) (2*δ*i)
  have a₂ := subTo_spec w 47 ((e.regs _ (by decide)).trans h.one) (get_put ..)
  have l := e.set le_rfl (by decide) (1-2*δ*i)
  have a₃ := maxTo_spec w 47 ((l.regs _ (by decide)).trans h.zero) (get_put ..)
  have o := l.set le_rfl (by decide) (target δ i)
  have a₄ := mulTo_spec w 48 ((o.upper _ (by decide)).trans h.amount)
    ((get_other _ _ ne).trans ((get_other _ _ ne).trans ((get_other _ _ ne).trans frac)))
  have fr := o.set (by decide) le_rfl (G.allowance i*c)
  exact ⟨_,a₁.within.seq (a₂.within.seq (a₃.seq a₄.within)),fr,
    h.toInputs.band fr (by decide) (by decide),(fr.regs _ (by decide)).trans h.half,
    (fr.regs _ (by decide)).trans h.two,(fr.regs _ (by decide)).trans h.minus,
    (get_other _ _ (by decide)).trans (get_put ..),get_put ..,
    (fr.upper _ (by decide)).trans h.minusTwo,fr.vector h.pairAt (by decide),
    fr.vector h.cutAt (by decide),h.size,h.roomV⟩

def ask (j k : Slot) : Workspace.Program := .seq (parameters j k) probeGame

theorem ask_spec (h : Stage G C T w a u v S δ i s)
    (idx : get s j = .inr (i : ℝ)) (frac : get s k = .inr c) (ne : k ≠ 47)
    (pos : 0 < G.allowance i*c) :
    ∃ t, Clock.Checked w (ask j k) s t (6+probeTime G C T) (6+probeSpace G C a) ∧
      Band a s t 47 60 18 ∧ Stage G C T w a u v S δ i t ∧
      Market G C T w a u v S (target δ i) (G.allowance i*c) t ∧
      outcome a t (G.probe C u v S (target δ i) (G.allowance i*c) (le_max_left _ _) T) := by
  obtain ⟨m,prep,e,req⟩ := parameters_spec h idx frac ne
  obtain ⟨t,run,l,save,market,res⟩ := probeGame_spec req (le_max_left _ _) pos
  have keep (j : Slot) (lo : 50 < j) (hi : j < 55) :=
    (save j lo hi).trans (e.upper j (lt_trans (by decide) lo))
  exact ⟨t,run.prepend prep,(e.relax le_rfl (by decide) le_rfl).trans
    (l.relax (by decide) le_rfl le_rfl),⟨market.toInputs,market.half,market.two,
    market.minus,market.minusTwo,(keep _ (by decide) (by decide)).trans h.dec,
    (keep _ (by decide) (by decide)).trans h.amount,(keep _ (by decide) (by decide)).trans h.quarter,
    (keep _ (by decide) (by decide)).trans h.ratio,market.pairAt,market.cutAt,h.size,h.roomV⟩,
    market,res⟩

end GraphAlgorithms.Congestion.Network.Balance
