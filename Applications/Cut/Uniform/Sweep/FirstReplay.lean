import Algorithms.Graph.Sweep.FirstWork
import Algorithms.Graph.Sweep.Work
import Algorithms.Matrix.Order.Middle
import Applications.Cut.Uniform.Sweep.Theory.FirstChoice
import Applications.Cut.Uniform.Game.Theory.Metered

/-! Exact agreement with both signs, the upper median and the first accepted
event of the measured slow branch. The threshold is a scalar input. -/
namespace UniformCut.FirstOrder
open GraphAlgorithms
open GraphAlgorithms.Sweep
open MatrixAlgorithms (Vec)
open Finset CutCertificate
noncomputable section
variable {n m : ℕ} {G : GraphAlgorithms.Graph n m} {x : Vec n} {π : Order n}
  {z : Fin n} {A r μ : ℝ} {b : Bool} {p k : ℕ} {S : Finset (Fin n)}

open MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic Work

def selection (G : GraphAlgorithms.Graph n m) (x : Vec n) (A : ℝ) (d : ℕ) :=
  (SweepScan.choose (List.finRange n) (List.finRange m) G.src G.dst G.weight A x d).1.toFinset

theorem selected {d : ℕ} (room : n + 2*m + 1 ≤ 2^d) (pos : 0 < n)
    (sorted : Monotone (x ∘ π)) (sel : First G x π A (n-1) p) :
    selection G x A d = side π p := by
  let z : Fin n := ⟨n/2,by omega⟩
  have eq : (SweepScan.medianMeter (List.finRange n) x d).1 = x (π z) := by
    dsimp only [SweepScan.medianMeter]
    rw [(SweepScan.sortMeter_spec _ d ((List.finRange n).map x) (by simp; omega)).1]
    rw [show (List.finRange n).map x = List.ofFn x by
      apply List.ext_getElem <;> simp]
    exact Tournament.sorted_middle pos sorted
  rw [← same sorted (show z.val = n/2 from rfl) sel]
  unfold selection SweepScan.choose
  dsimp only
  rw [eq,(SweepScan.both_spec _ _ _ _ _ _ _ d (by simpa)).1]
  unfold choose events
  generalize (SweepScan.candidates ..).head? = l
  rcases l with _ | ⟨b,r⟩
  · simp
  ext i
  simp [Sides.selected,mem]

def indicatorList (G : GraphAlgorithms.Graph n m) (x : Vec n) (A : ℝ) :=
  List.ofFn (Cut.indicator (selection G x A (depth n)))

theorem slow_spec {w : ℕ} {s : D} (pos : 0 < n) (density : m ≤ n^2)
    (space : Space w n m) (input : OutputsSlice s.mem 0 (orderedEnc.encode (request G x,A))) :
    ∃ t, ExecWithin w ordered s t (orderedTime n m) ∧
      slice 19 vectorEnc w (indicatorList G x A) t := by
  obtain ⟨t,run,π,p,sorted,best,out⟩ := ordered_spec (G := G) (x := x) (A := A) pos space input
  rw [indicatorList,selected (sweep_room density) pos sorted best]
  exact ⟨_,run,out⟩

abbrev Input := {b : GraphAlgorithms.EnergyInput × ℝ // 0 < b.1.n ∧ b.1.m ≤ b.1.n^2}

def enc : ValueEncoding real Input := orderedEnc.comap Subtype.val Subtype.val_injective

theorem slow_work : UniformComputableInOLogWord enc vectorEnc
    (fun b => indicatorList b.val.1.graph b.val.1.x b.val.2) (fun b => orderedSize b.val) (· + 1) := by
  have realizes : RAMLib.Realizes ordered
      (fun w b s => Space w b.val.1.n b.val.1.m ∧ OutputsSlice s.mem 0 (enc.encode b))
      (slice 19 vectorEnc) (fun b : Input => indicatorList b.val.1.graph b.val.1.x b.val.2)
      (fun b => orderedTime b.val.1.n b.val.1.m)
      (fun _ t => ∃ p : ℕ, t.regs 19 = .inl p) := by
    rintro w b s ⟨space,cells⟩
    obtain ⟨t,run,out⟩ := slow_spec (G := b.val.1.graph) (x := b.val.1.x)
      (A := b.val.2) b.property.1 b.property.2 space cells
    exact ⟨_,run,out,_,out.choose_spec.1⟩
  apply realizes.work (k := 8) (c := 109) (by decide) (by decide) (by decide)
  · intro b w hw _
    have ⟨wide,fit⟩ := space_of_width hw
    rw [orderedSize,Nat.mul_add b.val.1.n,mul_one] at fit
    exact ⟨⟨wide,by unfold GraphAlgorithms.Sweep.vertices out scores; omega⟩,initial_slice _⟩
  intro b
  rw [orderedSize,orderedTime,Nat.mul_add b.val.1.n,mul_one]
  omega

theorem slow_time {w : ℕ} (pos : 0 < n) (density : m ≤ n^2)
    (wide : width (request G x) w) :
    ∃ j, ExecutesSlice (M := real) w (ordered.program 19)
      (.initList (.inl 0) (orderedEnc.encode (request G x,RealCut.factor (List.finRange n))))
      (vectorEnc.encode (List.ofFn (Cut.indicator
        (Metered.slow (List.finRange n) (List.finRange m) G.src G.dst G.weight x).1.toFinset))) j ∧
      j ≤ 109*n+41*m+19*(n*Nat.log 2 n)+62 := by
  have space := (entry_width _ _ wide).1
  obtain ⟨_,⟨j,le,run⟩,out⟩ := slow_spec (G := G) (x := x)
    (A := RealCut.factor (List.finRange n)) pos density space (initial_slice _)
  unfold Metered.slow
  rw [List.length_finRange]
  exact ⟨_,out.halt run ((by decide : ordered.size < 2^8).trans_le
    (Nat.pow_le_pow_right (by decide) space.1)),by unfold orderedTime at le; omega⟩

end
end UniformCut.FirstOrder
