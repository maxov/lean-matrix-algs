import Applications.Cut.Uniform.Complexity.Theory.Complete
import Applications.Cut.Uniform.Game.ExactWork

/-! High probability and pathwise work on the same engine, states and
rounded tapes. The block bound uses supplied setup and solve prices. The two separate
machine bounds use supplied solve outputs or compute them by dense inversion. -/
namespace UniformCut.Game
open Sides RealCut Observed SparseTests Work MeasureTheory
noncomputable section

variable {n m q : ℕ} {L : Type} {src dst : Fin m → Fin n}
  {u : Fin m → ℝ} {t : ℝ} {F : Side ℝ (List.finRange n)}
local notation "vs" => List.finRange n
local notation "es" => List.finRange m
local notation "is" => List.finRange q

set_option maxHeartbeats 800000 in
theorem verified (G : Graph vs es src dst) (hn : 2 ≤ n)
    (conn : Network.Connected es src dst) (hu : ∀ e, 0 < u e)
    (cert : Clipping.Certificate vs es src dst u t F)
    (test : Fin q → Side ℝ vs) (K : ℝ) (ne : is ≠ []) (hK : 1 ≤ K)
    (ls : List L) (owner : L → Fin n → Option (Fin q)) (lay : Layout vs is test ls owner)
    (route : Routing.Routes vs es
      (fun e => Rates.natR (Routing.integerCapacity vs es t u e)) src dst test K)
    (d c : ℕ) (hd : 1 ≤ d) (top : 2*K ≤ ((bits n ^ d : ℕ) : ℝ))
    (levels : ls.length ≤ bits n ^ d)
    (setup sdd : ℕ) (setup_le : setup ≤ (n+m)*bits n ^ d)
    (sdd_le : sdd ≤ (n+m)*bits n ^ d) :
    let P := bits n ^ d
    let r := precision (vs).length d c
    let N := limit es is (2*K)
    N ≤ 5*P^3 ∧
    ∃ (i : Fin q) (B : Tape.Engine G (Fin m ⊕ Fin q) (Tape.Labels es is (2*K))),
      B.u = Clipping.clip vs es t u ∧ B.K = 2*K ∧
      let start := Tape.initial es is test (2*K) i
      let tape := Tape.rounded vs (72*r) (Tape.accuracy vs es (tolerance r))
      let frames := fun z => MatchTurn.frames B d c (tolerance r) N start (tape z)
      let answer := fun z => B.output (MatchTurn.experiment (Fin n) (vs).length d c (tolerance r))
        N start (tape z)
      (∀ z, let bill := Metered.bill vs es src dst is ls owner B.u (2*K) d c setup sdd (frames z)
            bill.1 ≤ 400*(3*d+c+4)*P^4 ∧ bill.2 ≤ 30000*(3*d+c+4)^2*m*P^5 ∧
            ∀ w, Cslib.WordRAM.logWidth 10
              (volume n m q (entries es src dst ls owner).length d c) ≤ w →
              Measured B ls owner N d c (tolerance r) start (tape z) w
                (640000*(3*d+c+4)^2*(n+m)*P^5) ∧
              (Cslib.WordRAM.logWidth 10 (exactVolume n m r) ≤ w →
                Exact B ls owner N d c (tolerance r) start (tape z) w
                  (640000*(3*d+c+4)^2*(n+m)*P^5 + N*exactCost n m r))) ∧
      (tapeLaw (drawLaw (Fin n) Cauchy.law)).real
        {z | ¬ ((∃ Z : Side ℝ vs, answer z = some Z ∧
               Accurate vs es src dst u (Clipping.choose vs es src dst u Z F)) ∧
               SmallCodes vs es r N z)} ≤ ((n:ℝ)^c)⁻¹ := by
  obtain ⟨cap,i,B,bu,bk,bj,bq,bb,all,risk⟩ :=
    Work.measured G (by simpa) conn hu cert is test K ne hK ls owner lay route d c hd
      (by simpa using top) (by simpa) setup sdd (by simpa) (by simpa)
  let r := precision (vs).length d c
  let start := Tape.initial es is test (2*K) i
  let tape := Tape.rounded vs (72*r) (Tape.accuracy vs es (tolerance r))
  refine ⟨by simpa using cap,i,B,bu,bk,?_,?_⟩
  · intro z
    have h := all z
    refine ⟨by simpa using h.1,by simpa using h.2,?_⟩
    intro w wide
    have run := near_linear B lay bj bq bb start d c (tolerance r) (tape z)
      (by simpa using cert.length_bound) hd ne (bk.le.trans top) levels wide
    rw [bk] at run
    refine ⟨run,fun wide' => ?_⟩
    exact Measured.exact B ls owner _ d c (tolerance r) start (tape z) run wide'
  · have bound := risk
    rw [show ((n:ℝ)^c)⁻¹ = (((vs).length:ℝ)^c)⁻¹ by rw [List.length_finRange]]
    refine (measureReal_mono ?_).trans bound
    intro z bad
    by_contra h
    obtain ⟨⟨Z,hz,acc⟩,codes⟩ := not_not.mp h
    apply bad
    refine ⟨⟨Z,?_,acc⟩,codes⟩
    dsimp only at hz
    rw [MatchTurn.play_eq B lay cert.length_bound bj bq bb,MatchTurn.finish] at hz
    exact (Option.map_injective Subtype.val_injective) hz

end
end UniformCut.Game
