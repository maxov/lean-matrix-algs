import Algorithms.Graph.FairFlow.Dual

/-! One round of the fair-flow game. A positive score emits a cut and jumps to the iteration limit. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {u v : V} {S : Finset V} {r b : ℝ} {p : V → ℝ}


open RAMLib.Registers RAMLib.Algebraic

def process (G : Network V E) (C : I → Finset V) (u v : V) (S : Finset V)
    (r b : ℝ) (hr : 0 ≤ r) (T : ℕ) :=
  play (G.exchange C u v S r b hr) (fun f => G.readout C (G.imbalance u v S f))
    blend 0 (rate T)

def Playing (G : Network V E) (C : I → Finset V) (u v : V) (S : Finset V)
    (r b : ℝ) (hr : 0 ≤ r) (T a i : ℕ) (s : Machine) : Prop :=
  match process G C u v S r b hr T i with
  | .inl Z => i = steps I T ∧ get s 59 = .inr 1 ∧ Stored a s 25 (COO.flatten (indicator Z))
  | .inr (y,g) => get s 59 = .inr 0 ∧ Vectors a s y g

def proceed : Workspace.Program :=
  .seq acceptTrade (.op (.alu .add (saved 24 60) ![saved 24 60,saved 24 38]))

def finish : Workspace.Program :=
  .seq rejectTrade <| .seq (.op (.const (saved 24 59) (.rational 1)))
    (.op (.copy (saved 24 60) (saved 24 40)))

def exchangeRound : Workspace.Program :=
  .seq testTrade (.branch (.test .lt ![saved 24 37,saved 24 58]) finish proceed)

theorem exchangeRound_spec (h : Market G C T w a u v S r b s) (hr : 0 ≤ r) (hb : 0 < b)
    (active : Playing G C u v S r b hr T a i s) (lt : i < steps I T)
    (idx : get s 60 = .inr (i : ℝ)) :
    ∃ t j, ExecWithin w exchangeRound s t (exchangeTime G C) ∧ i < j ∧ j ≤ steps I T ∧
      Playing G C u v S r b hr T a j t ∧ get t 60 = .inr (j : ℝ) ∧ Band a s t 55 60 20 := by
  rw [Playing] at active
  cases eq : process G C u v S r b hr T i with
  | inl Z =>
    rw [eq] at active
    exact (lt.ne active.1).elim
  | inr pair =>
    obtain ⟨y,g⟩ := pair
    rw [eq] at active
    obtain ⟨flag,vec⟩ := active
    let p := anchored u v S (G.prices C y)
    let z := G.offer S r p b
    let f := G.trade S r p z.take
    let score := ∑ i, G.gradient p i * f i
    obtain ⟨m,run,e,prices,flow,price,sc⟩ := testTrade_spec h hr hb vec.weights
    have k := h.keep e (by decide) (by decide)
    have test := lt_eval (s := m) (a := saved 24 37) (b := saved 24 58) (x := 0) (y := score)
      w k.zero sc
    have next : process G C u v S r b hr T (i+1) =
        if score ≤ 0 then .inr (Weights.update (rate T) y (G.readout C (G.imbalance u v S f)),blend i g f)
        else .inl ((G.discount S r hr).sweep u v (dualPrice S p z.price) (r*G.cut S-b)).1 := by
      unfold process at eq ⊢
      rw [play,eq]
      dsimp only [exchange]
      split_ifs <;> rfl
    by_cases ok : score ≤ 0
    · rw [ite_eq_left ok] at next
      obtain ⟨t,ex,l,out⟩ := acceptTrade_spec k ((e.upper _ (by decide)).trans idx)
        ⟨e.vector vec.weights (by decide),e.vector vec.mean (by decide)⟩ flow
      have fr := (e.relax le_rfl le_rfl (by decide)).trans (l.relax le_rfl (by decide) le_rfl)
      have add := exec_add (s := t) (w := w) (dst := saved 24 60) (a := saved 24 60)
        (b := saved 24 38) (x := (i : ℝ)) (y := 1) ((fr.upper _ (by decide)).trans idx)
        ((fr.regs _ (by decide)).trans h.one)
      have advance : ExecWithin w proceed m (put t 60 (i+1)) (acceptTime G C+1) :=
        ex.seq add.within
      have no := test.trans (show some (decide (0 < score)) = some false by simp [ok.not_gt])
      refine ⟨_,i+1,(run.seq (Cslib.Program.ExecWithin.branch_neg no advance)).mono ?_,
        by omega,lt,?_,by rw [get_put,Nat.cast_succ],
        (fr.relax le_rfl (by decide) le_rfl).set (by decide) le_rfl _⟩
      · unfold exchangeTime; omega
      rw [Playing,next]
      exact ⟨(get_other _ _ (by decide)).trans ((fr.upper _ (by decide)).trans flag),
        out.weights.put_field _ _,out.mean.put_field _ _⟩
    rw [ite_eq_right ok] at next
    obtain ⟨t,ex,l,res⟩ := rejectTrade_spec k hr prices price
    have fr := e.trans (l.relax (by decide) le_rfl le_rfl)
    have stop : ExecWithin w finish m (put (put t 59 1) 60 (steps I T)) (rejectTime G+(1+1)) :=
      ex.seq (exec_one.within.seq (exec_realCopy (s := put t 59 1) (a := saved 24 40)
        (u := (steps I T : ℝ)) ((get_other _ _ (by decide)).trans
          ((fr.regs _ (by decide)).trans h.count))).within)
    have yes := test.trans (show some (decide (0 < score)) = some true by simp [lt_of_not_ge ok])
    refine ⟨_,steps I T,(run.seq (Cslib.Program.ExecWithin.branch_pos yes stop)).mono ?_,
      lt,le_rfl,?_,get_put ..,((fr.relax le_rfl (by decide) (by decide)).set
        (by decide) (by decide) _).set (by decide) le_rfl _⟩
    · unfold exchangeTime; omega
    rw [Playing,show process G C u v S r b hr T (steps I T) = _ from play_stopped next lt]
    exact ⟨rfl,(get_other _ _ (by decide)).trans (get_put ..),(res.put_field _ _).put_field _ _⟩

end GraphAlgorithms.Congestion.Network.Balance
