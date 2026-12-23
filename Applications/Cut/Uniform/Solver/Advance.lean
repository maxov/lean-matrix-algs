import Applications.Cut.Uniform.Solver.Feedback
import Applications.Cut.Uniform.Solver.Assembly.Request

/-! One rate iteration on a prepared request. The continuation gets
the rounded occupation at a fixed address and the exact adaptive law
of the tickets used to produce it. -/
noncomputable section
namespace UniformCut.RAM.RateLoop
open MatrixAlgorithms GraphAlgorithms GraphAlgorithms.Elim GraphAlgorithms.Elim.Incidence
open Conditioning RAMLib RAMLib.Online RAMLib.Online.Flat
variable {n m k p j w h v pc H T r : ℕ} {G : GraphAlgorithms.Graph n m} {α x : Vec n}
    {s : Data 25} {prog : Program 25} {score : Score (Exit 25)} {wide : 2^1 < 2^v}

def advance (h n m k prec : ℕ) : Flat.Block 25 :=
  .seq (Solve.call sampler (h+n+n) n m k) (.cpu (update n prec h))

def advanceTime (src : Online.Source) (n m k prec : ℕ) :=
  Solve.time src n m k prec + feedbackTime n prec

theorem advance_spec (edges : ∀ e, G.src e ≠ G.dst e)
    (place : Placed (Source.coin v wide) prog pc (advance h n m k (solverBits p j)))
    (input : Cslib.GenericRAM.OutputsSlice s.mem (Assembly.next n h)
      (Assembly.job G α x r (solverBits p j) (logCopies n k) k).front)
    (hn : 0 < n)
    (hw : Machine.Stream.Wide n m (logCopies n k) (solverBits p j) k w)
    (room : Assembly.next n h+2^w ≤ 2^v) (timed : score.deadline = true)
    (f : Adaptive.Tickets n m k → ℝ)
    (miss : ∀ u, ¬ Accepts G α p j w (r,x) u → 1 ≤ f u)
    (done : ∀ u z, Accepts G α p j w (r,x) u →
      Updated s z w (h+n+n) h (step G α p j w (r,x) u).2 →
      Bound (Flat.step (Source.coin v wide) prog) score
        (pc+(advance h n m k (solverBits p j)).size,z) H T (f u)) :
    Bound (Flat.step (Source.coin v wide) prog) score (pc,s) H
      (advanceTime (Source.coin v wide) n m k (solverBits p j)+T)
      ((Adaptive.law .binary k (query G edges x)).mean f) := by
  let rhs := SDD.target (rounds n) r α
  let a := Machine.systemInput G (fun i => (x i)⁻¹) rhs (solverBits p j)
  have bits : 4*solverBits p j < 2^w := (Machine.fits_scale a (logCopies n k)
    (Machine.Stream.width_limits hw).1).2.2
  have fit : SDD.rootSteps (solverBits p j) < 2^v := by
    unfold Assembly.next at room
    unfold SDD.rootSteps
    omega
  by_cases box : InRange G x
  case neg =>
    apply (Bound.late timed).mono le_rfl le_rfl
    let L := Adaptive.law .binary k (query G edges x)
    exact (L.const 1).symm.le.trans (L.mono (fun u => miss u (fun h => box h.choose)))
  rw [query,dite_eq_left box,advanceTime,Nat.add_assoc]
  refine Solve.call_spec (G := G) (b := rhs) (τ := rateTarget n m) (h := h+n+n)
    (d := fun i => (x i)⁻¹) place.left input (SDD.Bounds.pos box) hn hw room timed
    (Accepts G α p j w (r,x)) f miss ?_ ?_
  · intro u hu
    obtain ⟨_,fast,y,eq⟩ := hu
    simp only [probe,dite_eq_left box] at eq
    exact ⟨fast,y,eq⟩
  intro u y z ok ans ret
  obtain ⟨t,go,updated⟩ := update_spec ret (p := h) (by omega) room fit
  have eq : probe G α p j w r x u = some y := by
    rw [probe,dite_eq_left box]
    exact ans
  have ready : Updated s t w (h+n+n) h (step G α p j w (r,x) u).2 := by
    simp only [step,eq,Option.getD_some]
    exact updated
  have pay : score.pay (feedbackTime n (solverBits p j)) 0 = 0 := by
    simp [Score.pay,(score.limited timed).1]
  rw [← zero_add (f u),← pay]
  apply Bound.cpu place.right go.within
  simpa only [advance,Flat.Block.size,Nat.add_assoc] using done u t ok ready

end UniformCut.RAM.RateLoop
