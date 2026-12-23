import Applications.Cut.Uniform.Family.Install

/-! Follow the branch for the measured scale through the final mask.
The paths before and after the selected branch contain no draws. -/
noncomputable section
namespace UniformCut.RAM.Family
open GraphAlgorithms MatrixAlgorithms Work RAMLib RAMLib.Online RAMLib.Online.Flat
open GraphAlgorithms.Congestion.Network
variable {n m clock : ℕ} {G : GraphAlgorithms.Graph n m} {t : ℝ} {F : Sides.Side ℝ (List.finRange n)}
    {cert : Clipping.Certificate (List.finRange n) (List.finRange m) G.src G.dst G.weight t F}
local notation "N" => Fintype.card (Fin n)
local notation "M" => Fintype.card (Fin m)
local notation "P" => base n m
local notation "W" => width n m
local notation "src" => source n m
local notation "code" => program n m
local notation "prog" => Flat.Block.program (program n m) 8
local notation "goalScore" => failureScore (Hierarchy.Answer G (width n m))

def selectTime (H : Congestion.Network (Fin n) (Fin m)) :=
  installTime H + Numerical.Board.playTime (source n m) N M (H.autoBits+1) + (2*largest n+2)

theorem select_spec (edges : ∀ e, G.src e ≠ G.dst e) (hn : 2 ≤ n)
    (pos : ∀ e, 0 < G.weight e) (conn : Network.Connected (List.finRange m) G.src G.dst)
    {z : Data 25} {a : D} (data : Prepared G (P) cert a) (clock : ℕ) :
    let H := roundedNetwork G.src G.dst cert
    H.autoBits ≤ largest n → H.WithScale a.mem z → z.regs 24 = .inl H.autoBits →
    Bound (step (src) (prog)) (goalScore) ((signPhase (Hierarchy.stage (P))).size,z)
      clock (selectTime H) (3*((n:ℝ)^5)⁻¹) := by
  intro H le raw key
  have fit := program_fit n m
  have place := (Placed.top (s := src) (code) 8 fit).right
  rw [zero_add] at place
  obtain ⟨pc,y,i,j,body,regs,mem,enter,leave,cost⟩ :=
    place.dispatch (by decide) key le (show largest n < 2^(W) by have := scale_fit n m; omega)
  have state : H.WithScale a.mem y := raw.keep mem (fun k h _ => regs k h)
  obtain ⟨u,run,loss,result⟩ := install_spec edges hn pos conn data le state
  have tail := Hierarchy.playAt G cert edges hn conn (wide := wide n m) (clock := clock)
    (score := goalScore) (T := j+1) result rfl body.right (by
      intro x answer ret valid
      have stop := (code).halt (s := src) (x := x.2) 8 fit (by rw [← ret]; exact valid)
      have last := Bound.halt (v := goalScore) (H := clock) stop (le_refl (0:ℝ))
        (by rw [← ret,Prod.mk.eta]; simp [failureScore,Score.timed,Random.miss,answer])
      have back := Bound.chain (leave x.2) last
      simpa only [branch,Flat.Block.size,Nat.add_assoc,failureScore,Score.timed,Score.pay,
        mul_zero,zero_add,add_zero] using! back)
  have all := Bound.chain enter (Bound.cpu body.left run tail)
  have free (i : ℕ) : (goalScore).pay i 0 = 0 := by simp [failureScore,Score.pay,Score.timed]
  rw [free,free,zero_add,zero_add] at all
  apply all.mono le_rfl _ le_rfl
  change i+(installTime H+(Numerical.Board.playTime (src) N M (H.autoBits+1)+(j+1))) ≤ _
  unfold selectTime
  omega

end UniformCut.RAM.Family
