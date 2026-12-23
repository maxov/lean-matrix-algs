import Algorithms.Laplacian.Resistance.Automatic
import Computation.Random.Online.Phases
import Computation.Parameters.Compile

/-!
# Weight-independent peak workspace for effective resistance

Measure the duration of the deterministic preparation phase on each
input. This duration contributes to the deadline, but only addresses
below the first sign are writable during the pass. The rest of the
program receives a fixed budget independent of the edge weights, even
on executions that would fail the elimination work limits.
-/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance.Request
open MatrixAlgorithms RAMLib Elim Online Online.Flat
open Cslib.GenericRAM.Algebraic
variable {q i w L : ℕ}

namespace Dimensions
variable (d : Dimensions)

def restCost := afterCost d.n d.m d.count d.K d.Y + 18

theorem tail_fit (fit : d.build.size < 2^w) : d.tail.size < 2^w := by
  simp only [build,allPairs,Block.size] at fit
  unfold tail
  omega

theorem tail_reference {u : ℕ} (G : Graph d.n d.m) (h : G.PositiveConnected) (hk : 0 < d.K)
    (hy : 0 < d.Y) (space : Allocation d.n d.m d.count d.K d.Y (batchEnd d.n d.m d.count) u w)
    (fit : d.tail.size < 2^w) (two : 2^1 < 2^w) {x : Data 32}
    (data : Cslib.GenericRAM.OutputsSlice x.mem 0 (preparedEnc.encode (prepared G d.tolerance))) :
    (Trial.check d.tail 23 (returned h d.count w d.tolerance) 0).risk (Source.coin w two)
      d.restCost (0,x) ≤ 5/d.K := by
  have large : (1:ℝ) ≤ d.Y := by exact_mod_cast hy
  have he : 0 < d.tolerance := by unfold tolerance; positivity
  have small : d.tolerance ≤ 1 := div_le_self (by norm_num) large
  have inv : 1/d.tolerance ≤ d.Y := by simp [tolerance]
  have valid := finishPairs_bound (c := d.tail) (H := d.restCost) h hk he small inv
    space rfl fit two (Placed.top _ _ fit) (zero_add _) data
  rw [Trial.check_zero,← failureScore_cost]
  exact valid.le _ le_rfl (fun _ => le_rfl)

theorem prefix_le (T j b : ℕ) (W : ℕ) (hy : 0 < d.Y)
    (schedule : j ≤ Parameters.time d.size i * 12)
    (paid : b ≤ 1+prepareCost d.m W d.tolerance) :
    Driver.cachedTime d i L d.restCost (T+j+b) + 9 ≤ T + 21 + (12+L)*Parameters.time d.size i +
      82000000000 * Resident.workload d.n d.m d.K d.Y W := by
  have h := Resident.clock_bound i L 0 d W hy
  unfold Driver.cachedTime fuel onlineCost at h
  unfold Driver.cachedTime restCost
  rw [Nat.add_mul]
  omega

end Dimensions

namespace Tolerances

private def RunsSchedule (D : Driver q) (a : CPU q) (i : ℕ) :=
  ∀ d (s : Source), Parameters.width (Dimensions.size d) i ≤ s.width →
    Refinement s (Parameters.Linked Dimensions.bank d D.enough)
      (Parameters.time d.size i) d.schedule a

private theorem compile :
    ∃ i L, ∃ (D : Driver (56+L+i)) (a : CPU (56+L+i)),
      RunsSchedule D a i ∧ D.Cached Dimensions.tail i L ∧
        D.Requests Dimensions.TapeRoom Dimensions.coins i := by
  obtain ⟨L,k,body⟩ := Dimensions.tail_metered.compile
  obtain ⟨j,init⟩ := Dimensions.schedule_template.compile
  let i := max k j
  let q := 56+L+i
  obtain ⟨c,h⟩ := body q (by unfold q i; omega)
  obtain ⟨a,run⟩ := init.mono (le_max_right k j) q (by unfold q i; omega)
  refine ⟨i,L,⟨by omega,c⟩,a,run,?_,?_⟩
  · intro d s wide
    exact (h d s ((Parameters.width_mono (le_max_left ..)).trans wide)).1.mono
      le_rfl (Nat.mul_le_mul_left L (Parameters.time_mono (le_max_left ..)))
  intro d w two wide
  exact (h d (Source.coin w two) ((Parameters.width_mono (le_max_left ..)).trans wide)).2 w two rfl

private def load (D : Driver q) (a : CPU q) : CPU q :=
  .seq (.seq (setup D.room 5) a) (Registers.rename (Registers.initial D.enough) preprocess)

private theorem workspace (D : Driver q) (a : CPU q) (d : Dimensions) {T b : ℕ} {xs : Cells}
    {x y : Data q}
    (first : Cslib.GenericRAM.Exec w (.seq (setup D.room 5) a) (initialState q xs) x T)
    (prep : Cslib.GenericRAM.Exec w (Registers.rename (Registers.initial D.enough) preprocess) x y b)
    (writes : WritesIn w (Registers.rename (Registers.initial D.enough) preprocess) x
      ↑(Finset.range (tapeBase d.m)))
    (fit : (D.withSetup (load D a)).size < 2^w) (two : 2^1 < 2^w) (i L : ℕ) :
    Workspace (Source.coin w two) ((D.withSetup (load D a)).program (D.out 23))
      (0,initialState q xs) (Driver.cachedTime d i L d.restCost (T+b))
      (Driver.cachedTime d i L d.restCost (T+tapeBase d.m)+9) := by
  let src := Source.coin w two
  let prog := (D.withSetup (load D a)).program (D.out 23)
  have place := (Placed.top (s := src) (D.withSetup (load D a)) (D.out 23) fit).left.cpuSeq
  have go := place.left.cpu first
  have tail := Flat.space src prog (0+(setup D.room 5).size+a.size+preprocess.size,y)
    (d.restCost+L*Parameters.time d.size i)
  have after := Flat.Space.cpu place.right prep writes (T := d.restCost+L*Parameters.time d.size i)
    (B := d.restCost+L*Parameters.time d.size i) (by
      simpa only [Block.size,Cslib.Program.Code.size,Registers.size,Nat.add_assoc] using tail)
  have bound := Workspace.of_space (Flat.Space.prepend go after)
  change Workspace _ _ _ _ (_ + 9) at bound
  simpa only [Driver.cachedTime,Finset.card_range,Nat.add_assoc] using bound

/-- Weight spread enters the deadline only. The second budget covers all
prefixes through that deadline, including failures. The fair-bit bound
applies at every clock, even beyond the deadline. -/
theorem peak : ∃ (i L : ℕ) (le : 32 ≤ 56+L+i) (prog : Program (56+L+i)) (k : ℕ),
    ∀ {n m : ℕ} (G : Graph n m) (h : G.PositiveConnected) (ε δ : ℝ),
      0 < ε → 0 < δ →
      let d := dims n m 5 ε δ
      let w := Parameters.width d.size k
      let base := cost 5 ε δ + 21 + (12+L)*Parameters.time d.size i
      let l := levels (m+n) d.K
      ∃ T, CheckedOn prog w T (input G ε δ)
        (fun x => x.1 = x.2.regs (Resident.bank le 23) ∧ Resident.Ready le h d.count w ε x.2) δ ∧
        T+9 ≤ base + 82000000000 * Resident.workload n m d.K d.Y (spread G) ∧
        (∀ two : 2^1 < 2^w, Workspace (Source.coin w two) prog (0,initialState _ (input G ε δ)) T
          (base + 82000000000 * ((m+n+1)*l^4*d.Y^2*(l+Nat.clog 2 d.Y)))) ∧
        d.count ≤ 256*levels (m+n) d.K*d.Y^2 ∧ BitBudget prog w (input G ε δ) d := by
  obtain ⟨i,L,D,a,run,impl,bits⟩ := compile
  obtain ⟨k,room⟩ := Dimensions.rooms_for (D.withSetup (load D a)).size i
  refine ⟨i,L,D.enough,(D.withSetup (load D a)).program (D.out 23),k,?_⟩
  intro n m G h ε δ he hd
  let d := dims n m 5 ε δ
  let w := Parameters.width d.size k
  obtain ⟨wide,pc,fit,hw,small⟩ := room d
  obtain ⟨space,_,two⟩ := allocation le_rfl hw
  have cap := space.large
  have pos := Nat.two_pow_pos (factorWidth d.n d.m d.K)
  unfold batchEnd batchBase tapeBase at cap
  change d.n+d.m+d.K+d.Y < 2^Parameters.width d.size k at small
  have hn : d.n < 2^w := by unfold w; omega
  have hy : d.Y < 2^w := by unfold w; omega
  have hk : d.K < 2^w := by unfold w; omega
  have fit' : COO.width d.m+2 < 2^w := by unfold w; omega
  obtain ⟨u,start,rel⟩ := setup_spec G D.room 5 he hd hn fit' hk hy
  obtain ⟨x,schedule,data⟩ := d.schedule_spec G (round_pos _) hy fit' space.rows
  obtain ⟨y,⟨j,time,go⟩,link⟩ := (run d (Source.coin w two) wide).exec Parameters.one_le_time rel schedule
  have valid : 0 < d.tolerance := by
    have : 0 < d.Y := round_pos _
    unfold Dimensions.tolerance
    positivity
  obtain ⟨z,⟨b,price,prep⟩,wr,out⟩ := preprocess_spec valid (spread_bound G) data hn
    (by change tapeBase d.m < 2^Parameters.width d.size k; unfold tapeBase; omega)
  rw [← link.data] at prep wr
  have writes := WritesIn.rename _ prep wr
  obtain ⟨v,ex,eq,frame⟩ := Registers.invoke D.enough prep
  have linked : Parameters.Linked Dimensions.bank d D.enough z v :=
    ⟨eq,fun l r e => (frame r (by omega)).trans (link.args l r e)⟩
  have ready : ∃ t, Cslib.GenericRAM.Exec w (load D a) (initialState _ (input G ε δ)) t
      (cost 5 ε δ+j+b) ∧ Parameters.Linked Dimensions.bank d D.enough z t :=
    ⟨v,(start.seq go).seq ex,linked⟩
  have risk := d.tail_reference G h (round_pos _) (round_pos _) space (d.tail_fit fit) two out
  have checked := D.correctAfter d 23 (returned h d.count w d.tolerance) d.restCost impl
    (input_fits G hn fit') ready (d.tail_fit fit) wide pc two risk
  have rows := Resident.count_bounds n m d.K (Y := d.Y) (round_pos _)
  refine ⟨_,checked.mono (Resident.usable rows.1 (rounded he)) ?_,
    d.prefix_le _ j _ _ (round_pos _) time price,?_,rows.2,
    fun q => bits d w q wide ⟨_,space⟩ (D.out 23) ready pc,bitCount_le ..⟩
  · exact_mod_cast rounded (x := (5:ℕ)) hd
  intro a'
  apply (workspace D a d (start.seq go) ex writes pc a' i L).mono
  have cap : tapeBase d.m ≤ 1+prepareCost d.m (0:ℕ) d.tolerance := by
    unfold tapeBase COO.width COO.height COO.weights COO.columns prepareCost
    have : d.m*52 ≤ d.m*(9*prepareBits (0:ℕ) d.tolerance+52) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  simpa only [Resident.workload,mul_zero,zero_mul,show Nat.clog 2 0 = 0 by decide,add_zero] using!
    d.prefix_le (L := L) (cost 5 ε δ) j _ 0 (round_pos _) time cap

end Tolerances
end GraphAlgorithms.Graph.Resistance.Request
