import Applications.Cut.Uniform.Reference.Power
import Applications.Cut.Uniform.Sweep.FirstReplay

/-! Identify the side obtained from the first passing vector. The graph
for the sweep uses scaled capacities, while the stopping test uses the
walk weights. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open MatrixAlgorithms GraphAlgorithms RealCut CutCertificate Sides PricedState
open RAMLib RAMLib.Registers RAMLib.Online.Flat
variable {n m k q w p : ℕ} {y : Exit 25} {b : Board n m (Fin q) (Fin k)} {σ : Active b} {u : Turn n m}
local notation "P" => Work.precision n Work.onlineExponent 5
local notation "D" => diagonalAt n m k p
local notation "vs" => List.finRange n
local notation "es" => List.finRange m

def sweepGraph {T : Type} (b : Board n m (Fin q) (Fin k)) (s : State n m (Fin q) T) :
    GraphAlgorithms.Graph n m :=
  ⟨b.G.src,b.G.dst,scaled b.G b.t s,by
    intro e
    have hu := Clipping.positive b.cert
    have hx := value_pos (graph b.G b.edges) b.conn hu s.X
    have cap := hu e
    unfold scaled factor sweepScale
    positivity⟩

def after (b : Board n m (Fin q) (Fin k)) (σ : Active b) (u : Turn n m) :=
  step b b.stateReady (Work.precision n Work.onlineExponent 5) (ticketWidth n) (σ.val) u

theorem Powered.choice (h : Powered p w y b σ u) (hit : y.2.regs 24 = .inl 0) :
    let s := σ.val
    let next := b.after σ u
    next.w = s.w ∧ next.labels = s.labels ∧
    ∃ x, Holds (view Walk.regs y.2) ((D)+n) x ∧
      FirstOrder.selection (b.sweepGraph s) x (factor vs) (Work.depth n) = next.X.val.toFinset := by
  classical
  intro s next
  let W := b.walk σ u.1.1
  let f := resolve W (P) (ticketWidth n) u.1.2
  let v := WalkCall.power f u.2.1
  have pos := (Work.bits_pos n).trans_le (Work.precision_ge n Work.onlineExponent 5)
  rcases h.answer with ⟨lim,_⟩|⟨_,i,lt,yes,past,vec⟩
  · have eq : 0 = 6*(P) := Sum.inl.inj (hit.symm.trans lim)
    omega
  have found : ∃ j, j < 6*(P) ∧ passes b W.weight (v (j+1)) := ⟨i,lt,yes⟩
  have first : Nat.find found = i := by
    apply (Nat.find_min' found ⟨lt,yes⟩).antisymm
    exact le_of_not_gt fun early => past _ early (Nat.find_spec found).2
  obtain ⟨Y,eq⟩ := h.ok.2.2.2.2 i lt yes
  change Y.val = (SweepScan.choose vs es b.G.src b.G.dst (scaled b.G b.t s) (factor vs)
    (WalkCall.power f u.2.1 (i+1)) (Tape.sortDepth n m)).1 at eq
  obtain ⟨l,ls,labels⟩ := List.exists_cons_of_ne_nil σ.property
  have val : next = {s with X := Y} := by
    change decideTurn b s W.weight (scaled b.G b.t s) f (P) u.2 = _
    change s.labels = _ at labels
    simp only [decideTurn,labels]
    rw [dite_eq_left found,first]
    rw [← eq,sideOr_eq]
  rw [val]
  refine ⟨rfl,rfl,v (i+1),vec,?_⟩
  have density : m ≤ n^2 := by simpa using b.cert.length_bound
  rw [Tape.sortDepth,ite_eq_left density] at eq
  exact congrArg List.toFinset eq.symm

end UniformCut.RAM.Numerical.Board
