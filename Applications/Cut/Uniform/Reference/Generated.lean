import Algorithms.Graph.Congestion.Construction
import Applications.Cut.Uniform.Reference.Policy
import Applications.Cut.Uniform.Reference.Theory.Generated

/-! The uniform-cut policy on edge arrays with a sampled congestion
hierarchy. Average the controller failure probability over the finite
preparation tape, charging a failed preparation at most one. -/
noncomputable section
namespace UniformCut.RAM
open GraphAlgorithms Sides Observed MeasureTheory Routing.Partitions
open GraphAlgorithms.Congestion (levels)
open GraphAlgorithms.Congestion.Network (qualityBound confidence)

variable {n m : ℕ} (G : GraphAlgorithms.Graph n m)

abbrev ControllerOutput (n : ℕ) :=
  (ℕ → Draw (Fin n)) → Option (Side ℝ (List.finRange n))

def controllerRisk (F : Side ℝ (List.finRange n)) (out : ControllerOutput n) :=
  (tapeLaw (drawLaw (Fin n) Cauchy.law)).real
    {z | ¬ ∃ S, answer G F (out z) = some S ∧ Approximation G S}

private theorem controller_choice {I : Type} [DecidableEq I]
    (loopfree : ∀ e, G.src e ≠ G.dst e) (hn : 2 ≤ n)
    (conn : Network.Connected (List.finRange m) G.src G.dst)
    {t : ℝ} {F : Side ℝ (List.finRange n)}
    (cert : Clipping.Certificate (List.finRange n) (List.finRange m) G.src G.dst G.weight t F)
    (is : List I) (test : I → Side ℝ (List.finRange n)) (ne : is ≠ [])
    (allI : ∀ i, i ∈ is) (K : ℝ) (hk : 1 ≤ K) (r c : ℕ) :
    ∃ out : ControllerOutput n,
      (∃ i, Tape.Produced (graph G loopfree)
        (Clipping.clip (List.finRange n) (List.finRange m) t G.weight)
        is test K i (72*r) (6*r) (Work.tolerance r) out) ∧
      (Work.CertifiedRun (graph G loopfree) G.weight t F is test K r c →
        controllerRisk G F out ≤ ((n:ℝ)^c)⁻¹) := by
  classical
  by_cases ok : Work.CertifiedRun (graph G loopfree) G.weight t F is test K r c
  · obtain ⟨i,out,_,_,run,risk⟩ := ok
    rw [List.length_finRange] at risk
    refine ⟨out,⟨i,run⟩,fun _ => (measureReal_mono ?_).trans risk⟩
    intro z bad
    left
    rintro ⟨Z, hz, good⟩
    exact bad ⟨_, by rw [answer, hz]; rfl, (accurate_iff G _).mp good⟩
  let i := is.head ne
  obtain ⟨_,out,_,_,run,_⟩ := Tape.compiled (graph G loopfree) (by simpa using hn)
    conn cert is test K ne allI hk i (72*r) (6*r) (Work.tol_pos r)
  exact ⟨out,⟨i,run⟩,fun e => (ok e).elim⟩

def UsesFamily (loopfree : ∀ e, G.src e ≠ G.dst e)
    (t K : ℝ) (r p : ℕ) (F : Side ℝ (List.finRange n))
    (ls : List (Fin n → Fin n)) (out : ControllerOutput n) :=
  limit (List.finRange m) (indices ls) K ≤ 5*(Work.bits n^(p+96))^3 ∧
  (∃ i, Tape.Produced (graph G loopfree)
    (Clipping.clip (List.finRange n) (List.finRange m) t G.weight)
    (indices ls) (test (vs := List.finRange n) ls (by simp)) K i (72*r) (6*r)
    (Work.tolerance r) out) ∧
  ∀ z, Compared G F (out z)

/-- A successful preparation tape has exact kernel traces and meets
the setup budget for every admissible choice of external prices. -/
def SetupCovered [Congestion.Network.FairRoutine (Fin n) (Fin m)] {b a : ℕ}
    (H : Congestion.Network (Fin n) (Fin m)) (p : ℕ) (u : Congestion.Network.Tape (Fin n) b a) :=
  ∀ fee fair localPrice other w,
    H.Priced b a fee fair → Congestion.Network.projectionWidth n m ≤ w →
    fair + localPrice ≤ Work.bits n^(p+32) → other ≤ (n+m)*Work.bits n^(p+95) →
    ∃ cost, H.ConstructionRun b a w fee localPrice u cost ∧ other + cost ≤ (n+m)*Work.bits n^(p+96)

/-- Both error sources in one bound. On every preparation tape the
controller uses the generated tests, even when the hierarchy fails.
Every completed answer includes the comparison on original weights. -/
theorem generated_supplied [Congestion.Network.FairRoutine (Fin n) (Fin m)]
    (hn : 2 ≤ n) (loopfree : ∀ e, G.src e ≠ G.dst e)
    (pos : ∀ e, 0 < G.weight e) (connected : ∀ S, Cut.Valid S → 0 < Cut.capacity G S)
    (density : m ≤ n^2) (c : ℕ) (p : ℕ := 0) :
    let vs := List.finRange n
    let es := List.finRange m
    let b := Work.hierarchyDepth (List.finRange n).length
    let a := confidence b b
    let K := 2 * qualityBound b a
    let r := Work.precision (List.finRange n).length (p+96) c
    ∃ t F, ∃ cert : Clipping.Certificate vs es G.src G.dst G.weight t F,
    ∃ out : Congestion.Network.Tape (Fin n) b a → ControllerOutput n,
      (∀ u, UsesFamily G loopfree t K r p F
        (levels id ((Work.roundedNetwork G.src G.dst cert).generate b a u).1) (out u)) ∧
      (∃ valid : Congestion.Network.Tape (Fin n) b a → Prop, SC.risk valid ≤ 1/2^b ∧
        ∀ u, valid u →
          let H := Work.roundedNetwork G.src G.dst cert
          SC.During (H.advance b a) (H.supplied b a) b ([],[]) u ∧ SetupCovered H p u ∧
          controllerRisk G F (out u) ≤ ((n:ℝ)^c)⁻¹) ∧
      SC.av (fun u => controllerRisk G F (out u)) ≤ 1/2^b + ((n:ℝ)^c)⁻¹ := by
  classical
  let vs := List.finRange n
  let es := List.finRange m
  let b := Work.hierarchyDepth (List.finRange n).length
  let a := confidence b b
  let K := 2 * qualityBound b a
  let r := Work.precision (List.finRange n).length (p+96) c
  let g := graph G loopfree
  have conn := (connected_iff G loopfree pos).mpr connected
  have den : es.length ≤ vs.length^2 := by simpa [es,vs] using density
  obtain ⟨t,F,cert,risk⟩ := Work.generated g (by simpa using hn) conn pos den c p
  let H := Work.roundedNetwork G.src G.dst cert
  let Ω := Congestion.Network.Tape (Fin n) b a
  let ls (u : Ω) := levels id (H.generate b a u).1
  have size : Fintype.card (Fin n) = vs.length := by simp [vs]
  obtain ⟨lo,hi,num⟩ := Work.generated_budget (show 2 ≤ (List.finRange n).length by simpa using hn)
  have hk : 1 ≤ K := by unfold K a b; linarith
  have ne (u : Ω) : indices (ls u) ≠ [] := indices_ne (by simpa using hn)
  have lay (u : Ω) := layout (ls u) size
  have pick (u : Ω) := controller_choice G loopfree hn conn cert
    (indices (ls u)) (test _ size) (ne u) (lay u).allI K hk r c
  choose out run good using pick
  let valid (u : Ω) := Work.CertifiedRun g G.weight t F (indices (ls u)) (test _ size) K r c ∧
    SC.During (H.advance b a) (H.supplied b a) b ([],[]) u ∧ SetupCovered H p u
  have budget : SC.risk valid ≤ 1/2^b := by
    apply le_trans _ risk
    apply SC.risk_mono
    intro u ok
    refine ⟨ok.2.1,ok.2.2.2.1,?_⟩
    intro fee fair localPrice other w price wide prices extra
    have input := Work.rounded_input g (by simpa [vs] using hn) cert
    have fit : Congestion.Network.projectionWidth (Fintype.card (Fin n)) (Fintype.card (Fin m)) ≤ w :=
      by simpa using wide
    obtain ⟨z,trace,le⟩ := input.charged localPrice price fit ok.2.2.2.1
    refine ⟨z,trace,(Nat.add_le_add_left le other).trans ?_⟩
    have setup := ok.2.2.2.2 fair localPrice other
      (by simpa only [List.length_finRange] using prices)
      (by simpa only [List.length_finRange] using extra)
    have eq : (vs.length+es.length)*Work.bits vs.length^(p+96) = (n+m)*Work.bits n^(p+96) :=
      by simp [vs,es]
    exact setup.trans_eq eq
  refine ⟨t,F,cert,out,fun u => ⟨?_,run u,fun z => compared G F (out u z)⟩,
    ⟨valid,budget,fun u ok => ⟨ok.2.1,ok.2.2,good u ok.1⟩⟩,?_⟩
  · have scale : Work.bits vs.length ^ 96 ≤ Work.bits vs.length ^ (p+96) :=
      Nat.pow_le_pow_right (Work.bits_pos _) (by omega)
    have lim := Work.layout_limit g (lay u) (d := p+96) (by omega) den (ne u) hk
      (hi.trans (Nat.cast_le.mpr scale)) (by
        have len : (H.generate b a u).1.length = b := Congestion.Network.generate_length _
        rw [List.length_finRange,Congestion.levels_length,len]; exact num.trans scale)
    simp only [List.length_finRange] at lim
    exact lim
  have point (u : Ω) : controllerRisk G F (out u) ≤ SC.miss (valid u) + ((n:ℝ)^c)⁻¹ := by
    by_cases ok : valid u
    · simpa [SC.miss,ok] using good u ok.1
    have le : controllerRisk G F (out u) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    simpa [SC.miss,ok] using le.trans (le_add_of_nonneg_right (by positivity : 0 ≤ ((n:ℝ)^c)⁻¹))
  apply (SC.av_mono point).trans
  rw [SC.av_add,SC.av_const]
  exact add_le_add_left budget _

theorem generated [Congestion.Network.FairRoutine (Fin n) (Fin m)]
    (hn : 2 ≤ n) (loopfree : ∀ e, G.src e ≠ G.dst e)
    (pos : ∀ e, 0 < G.weight e) (connected : ∀ S, Cut.Valid S → 0 < Cut.capacity G S)
    (density : m ≤ n^2) (c : ℕ) (p : ℕ := 0) :
    let vs := List.finRange n
    let es := List.finRange m
    let b := Work.hierarchyDepth (List.finRange n).length
    let a := confidence b b
    let K := 2 * qualityBound b a
    let r := Work.precision (List.finRange n).length (p+96) c
    ∃ t F, ∃ cert : Clipping.Certificate vs es G.src G.dst G.weight t F,
    ∃ out : Congestion.Network.Tape (Fin n) b a → ControllerOutput n,
      (∀ u, UsesFamily G loopfree t K r p F
        (levels id ((Work.roundedNetwork G.src G.dst cert).generate b a u).1) (out u)) ∧
      (∃ valid : Congestion.Network.Tape (Fin n) b a → Prop, SC.risk valid ≤ 1/2^b ∧
        ∀ u, valid u → SetupCovered (Work.roundedNetwork G.src G.dst cert) p u ∧
          controllerRisk G F (out u) ≤ ((n:ℝ)^c)⁻¹) ∧
      SC.av (fun u => controllerRisk G F (out u)) ≤ 1/2^b + ((n:ℝ)^c)⁻¹ := by
  obtain ⟨t,F,cert,out,uses,⟨valid,risk,ok⟩,avg⟩ :=
    generated_supplied G hn loopfree pos connected density c p
  exact ⟨t,F,cert,out,uses,⟨valid,risk,fun u h => (ok u h).2⟩,avg⟩

end UniformCut.RAM
