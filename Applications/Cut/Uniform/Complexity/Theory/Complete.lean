/-
  One controller, with its actual sequence of measured frames, for both
  the operation bound and the probability guarantee.
-/
import Applications.Cut.Uniform.Reference.Theory.Results
import Applications.Cut.Uniform.Experiment.Theory.MatchTurn
import Applications.Cut.Uniform.Complexity.Theory.InputBits
import Applications.Cut.Uniform.Reference.Theory.SingleWork
import Applications.Cut.Uniform.SparseTests.Theory.Union
import Applications.Cut.Uniform.Trials.Theory.Retries
import Applications.Cut.Uniform.Complexity.Theory.Capped

noncomputable section
namespace UniformCut.Work
open RealCut Observed CutCertificate Sides MeasureTheory
variable {V E I L : Type} {vs : List V} {es : List E} {src dst : E → V}

theorem vertices (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) : vs.length ≤ 2 * es.length := by
  have sub : vs ⊆ es.map src ++ es.map dst := by
    intro v _
    obtain ⟨e,h,hv⟩ := incident G conn n v
    rcases hv with hs | ht
    · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨e,h,hs⟩))
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨e,h,ht⟩))
  simpa [two_mul] using (List.subperm_of_subset G.ndV sub).length_le

def SmallCodes (vs : List V) (es : List E) (r N : ℕ) (z : ℕ → Draw V) : Prop :=
  ∀ k, k < N →
    let code := Grid.encode vs (72*r) (Tape.accuracy vs es (tolerance r)) (z k)
    (∀ i, |(code.1 i:ℝ)| ≤ 2^(54*r+1)) ∧
    (∀ j i, |(code.2 j i:ℝ)| ≤ 2^(54*r+1))

variable [DecidableEq V] [DecidableEq E] [DecidableEq I] [Fintype V] [Fintype E]
  {u : E → ℝ} {t : ℝ} {F : Side ℝ vs}

set_option maxHeartbeats 800000 in
/-- The high-probability event refers directly to the vertex list returned
    by measured replay, followed by the usual original-graph fallback.
    All operation inequalities hold even outside that event. -/
theorem measured (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (hu : ∀ e, 0 < u e)
    (cert : Clipping.Certificate vs es src dst u t F)
    (is : List I) (test : I → Side ℝ vs) (K : ℝ) (ne : is ≠ []) (hK : 1 ≤ K)
    (ls : List L) (owner : L → V → Option I) (lay : SparseTests.Layout vs is test ls owner)
    (route : Routing.Routes vs es
      (fun e => Rates.natR (Routing.integerCapacity vs es t u e)) src dst test K)
    (d c : ℕ) (hd : 1 ≤ d) (top : 2*K ≤ ((bits vs.length ^ d : ℕ) : ℝ))
    (levels : ls.length ≤ bits vs.length ^ d)
    (setup sdd : ℕ) (setup_le : setup ≤ (vs.length + es.length) * bits vs.length ^ d)
    (sdd_le : sdd ≤ (vs.length + es.length) * bits vs.length ^ d) :
    let P := bits vs.length ^ d
    let r := precision vs.length d c
    let N := limit es is (2*K)
    N ≤ 5*P^3 ∧
    ∃ (i : I) (B : Tape.Engine G (E ⊕ I) (Tape.Labels es is (2*K))),
      B.u = Clipping.clip vs es t u ∧ B.K = 2*K ∧ B.js = tests es is ∧
      B.q = Persistent.tests vs es src dst B.u test ∧ B.base = uniform es ∧
      let start := Tape.initial es is test (2*K) i
      let frames := fun z => MatchTurn.frames B d c (tolerance r) N start
        (Tape.rounded vs (72*r) (Tape.accuracy vs es (tolerance r)) z)
      let answer := fun z => MatchTurn.output (MatchTurn.play B is ls owner d c sdd
        (MatchTurn.forget start) (frames z))
      (∀ z, let bill := Metered.bill vs es src dst is ls owner B.u (2*K) d c setup sdd (frames z)
            bill.1 ≤ 400 * (3*d+c+4) * P^4 ∧
            bill.2 ≤ 30000 * (3*d+c+4)^2 * es.length * P^5) ∧
      (tapeLaw (drawLaw V Cauchy.law)).real
        {z | ¬ ((∃ Z : Side ℝ vs, answer z = some Z.val ∧
               Accurate vs es src dst u (Clipping.choose vs es src dst u Z F)) ∧
               SmallCodes vs es r N z)} ≤ ((vs.length:ℝ)^c)⁻¹ := by
  obtain ⟨calls,run,_⟩ := fast G n conn hu cert is test K ne hK ls owner lay route d c hd top levels
  obtain ⟨i,out,_,_,⟨B,bj,bq,bu,bb,bk,produced⟩,risk⟩ := run
  have den := cert.length_bound
  let r := precision vs.length d c
  let start := Tape.initial es is test (2*K) i
  let z' := Tape.rounded vs (72*r) (Tape.accuracy vs es (tolerance r))
  have paid (z : ℕ → Draw V) := MatchTurn.charged B lay den bj bq bb d c setup sdd
    (tolerance r) hd ne (bk.le.trans top) levels setup_le sdd_le start (z' z)
  refine ⟨calls,i,B,bu,bk,bj,bq,bb,?_,?_⟩
  · intro z
    have a := (paid z).2
    rw [bk] at a
    refine ⟨a.1,a.2.trans ?_⟩
    have m : vs.length + es.length ≤ 3*es.length := by
      have := vertices G n conn
      omega
    calc
      _ ≤ 10000 * (3*d+c+4)^2 * (3*es.length) * (bits vs.length ^ d)^5 := by gcongr
      _ = _ := by ring
  · refine (measureReal_mono ?_).trans risk
    intro z bad
    by_contra h
    change ¬ (¬ Success vs es src dst u F (out z) ∨ Huge V (limit es is (2*K)) r z) at h
    have good := not_or.mp h
    obtain ⟨Z,hz,acc⟩ := not_not.mp good.1
    apply bad
    refine ⟨⟨Z,?_,acc⟩,codes n cert (precision_ge _ _ _) z good.2⟩
    have same := (paid z).1
    rw [bk] at same
    rw [produced] at hz
    exact same.trans (congrArg (Option.map Subtype.val) hz)

end UniformCut.Work
