import Applications.Cut.Uniform.Fixed.Resources

/-! Standalone deadline contracts for the two reference blocks.
Sampling pays for an unsuccessful sign phase and reserves the full
solver failure probability on every successful exit. -/
noncomputable section
namespace UniformCut.RAM.Fixed
open GraphAlgorithms MatrixAlgorithms RAMLib Work
open RAMLib.Parameters (Linked Word time width)
open GraphAlgorithms.Congestion.Network
open RAMLib.Online
open Family (Dimensions)
open Online.Flat
open Cslib.GenericRAM.Algebraic
variable {r w : ℕ} {s : Online.Source}
variable {n m : ℕ} {G : GraphAlgorithms.Graph n m}
local notation "N" => Fintype.card (Fin n)
local notation "M" => Fintype.card (Fin m)
local notation "fuel" => Family.clock n m

def allowance (n : ℕ) := 3*((n:ℝ)^5)⁻¹

def Ready (H : Congestion.Network (Fin n) (Fin m)) (a : D) (x : Exit 25) :=
  H.WithScale a.mem x.2 ∧ x.2.regs 24 = .inl H.autoBits

variable {t : ℝ} {F : Sides.Side ℝ (List.finRange n)}
    {cert : Clipping.Certificate (List.finRange n) (List.finRange m) G.src G.dst G.weight t F}
    {a : D} {hn' : 2 ≤ n} {density : m ≤ n^2} {wide : 2^1 < 2^w}
local notation "net" => roundedNetwork G.src G.dst cert
local notation "src" => signSource w wide
local notation "B" => autoBits (net)

theorem sampling (le : B ≤ Family.largest n)
    (room : Space ⟨n,m,B,hn',density,le⟩ w)
    (total : Family.time (net) ≤ fuel)
    (run : Cslib.GenericRAM.ExecWithin w (Hierarchy.stage (offset n))
      (initial G.network.rawCells) a (1+preprocessTime n m))
    (data : Prepared G (offset n) cert a) :
    (Trial.check (before n) 24 (Ready (net) a) (allowance n)).risk (src) (fuel)
      (0,start25 G.network.rawCells) ≤ ((n:ℝ)^3)⁻¹ := by
  have fit : (before n).size < 2^w := room.first
  let trial := Trial.check (before n) 24 (Ready (net) a) (allowance n)
  have done : 0 ≤ allowance n := by unfold allowance; positivity
  have place := Placed.top (s := src) (before n) 24 fit
  have bound := signPhase_spec (G := net) (wide := wide) (xs := G.network.rawCells)
    (H := fuel) (T := 1) (score := trial.score) run data.zero data.rounded room.input place rfl done
    (by
      intro z state key
      rw [zero_add]
      apply Trial.success fit _ (show Ready (net) a (z.regs 24,z) from ⟨state,key⟩) done
      rw [key]
      have high : Family.largest n+2 < 2^w := room.scale
      exact decide_eq_true (show B < 2^w by omega))
  refine (bound.le (fuel) le_rfl (fun _ => ?_)).trans (setup_risk hn' (net))
  apply le_trans _ total
  unfold Family.time Family.selectTime
  omega

private theorem playTime_same {a b : ℕ} (ha : 2^1 < 2^a) (hb : 2^1 < 2^b) (n m k : ℕ) :
    Numerical.Board.playTime (signSource a ha) n m k =
      Numerical.Board.playTime (signSource b hb) n m k := rfl

theorem solving (edges : ∀ e, G.src e ≠ G.dst e) (pos : ∀ e, 0 < G.weight e)
    (conn : Network.Connected (List.finRange m) G.src G.dst) (le : B ≤ Family.largest n)
    (room : Space ⟨n,m,B,hn',density,le⟩ w)
    (total : Family.time (net) ≤ fuel)
    (data : Prepared G (offset n) cert a) (z : Data 25) (state : (net).WithScale a.mem z) :
    (Trial.check (after n m (B)) 8 (Hierarchy.Answer G w) 0).risk (src) (fuel) (0,z) ≤ allowance n := by
  let code := after n m (B)
  have fit : code.size < 2^w := room.last
  let trial := Trial.check code 8 (Hierarchy.Answer G w) 0
  have place := Placed.top (s := src) code 8 fit
  have base := base_le ⟨n,m,B,hn',density,le⟩
  obtain ⟨u,run,loss,result⟩ := Family.installAt_spec edges hn' pos conn data base
    room.saved room.scale room.tickets le room.price state
  have rest := Hierarchy.playAt G cert edges hn' conn (wide := wide) (clock := fuel)
    (score := trial.score) (T := 1) result rfl place.right (by
      intro v answer ret valid
      have eq : (v.2.regs 8,v.2) = v := by rw [← ret,Prod.mk.eta]
      have stop := Trial.success (s := src) (a := code) (out := 8) (P := Hierarchy.Answer G w)
        (H := fuel) (x := v.2) fit (by rw [← ret]; exact valid) (by rw [eq]; exact answer)
        (le_refl (0:ℝ))
      rw [zero_add]
      exact stop)
  have bound := Bound.cpu place.left run rest
  have free (i : ℕ) : trial.score.pay i 0 = 0 := by simp [Trial.score,Score.timed,Score.pay]
  rw [free,zero_add] at bound
  refine bound.le (fuel) le_rfl (fun _ => ?_)
  apply le_trans _ total
  have same : Numerical.Board.playTime (src) N M (B+1) =
      Numerical.Board.playTime (Family.source n m) N M (B+1) :=
        playTime_same wide (Family.wide n m) ..
  change Family.installTime (net) + (Numerical.Board.playTime (src) N M (B+1)+1) ≤ _
  rw [same]
  unfold Family.time Family.selectTime
  omega

end UniformCut.RAM.Fixed
