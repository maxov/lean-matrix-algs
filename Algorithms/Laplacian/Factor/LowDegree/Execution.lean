import Algorithms.Laplacian.Factor.LowDegree.Prefix
import Algorithms.Laplacian.Factor.LowDegree.Cost
import Algorithms.Laplacian.Execution.Setup.Rates

/-! Run from graph records and scalar parameters through the final halt. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section
open Setup MatrixAlgorithms.SparseFactor
variable {n m r : ℕ} {δ η : ℝ}

def code : Flat.Block 24 := .seq (.cpu setupCode) (.seq (.cpu prepare) builder)

def allowance (kind : Words.Source) (n m : ℕ) (δ τ : ℝ) :=
  let plan := buildPlan kind n m δ τ
  plan.base + overhead (device kind n m δ τ 1) n (levels n (confidence n δ)) +
    (plan.perDraw+18)*Low.limit n m (Setup.copies n δ τ)

def budget (kind : Words.Source) (n m : ℕ) (δ τ : ℝ) :=
  deadline (allowance kind n m δ τ) n m (Setup.copies n δ τ) (confidence n δ)

def Rep (G : Graph n m) (hr : 0 < r) (w : ℕ) (z : Store (n+1)) (a : Flat.Exit 24) :=
  Low.Path (active n) (lapStart G r hr) z ∧ FactorRep w (z,0) a

def step (kind : Words.Source) (n m : ℕ) (δ τ : ℝ) :=
  machine (device kind n m δ τ 1) code 7

/-- The program reads the requested tolerance and computes its own
split count, digit width and radix. -/
theorem execution (G : Graph n m) (kind : Words.Source) (hn : 1 < n)
    (δ : ℝ) (he : 0 < η) :
    let src := device kind n m δ (η/2) 1
    let r := Setup.copies n δ (η/2)
    let k := confidence n δ
    let time := budget kind n m δ (η/2)
    let hr := pos n δ (half_pos he)
    Contract (step kind n m δ (η/2)) (Setup.start G 0 δ η 1) (Low.run (active n) (lapStart G r hr))
      (Rep G hr src.width) time (2*calls n m r k) time (loss n m r k (Setup.risk n m δ (η/2))) := by
  let src := device kind n m δ (η/2) 1
  let r := Setup.copies n δ (η/2)
  let k := confidence n δ
  let l := levels n k
  have hr := pos n δ (half_pos he)
  have allow : 2 ≤ l := by
    unfold l k
    rw [levels_eq,exponent]
    omega
  obtain ⟨_,hw,space,_,big⟩ := source_spec kind n m (precision 1) (exponent n δ) hr
  have fit : code.size < 2^src.width := lt_of_lt_of_le (by decide) big
  have place := Flat.Placed.top (s := src) code 7 fit
  have nn : 0 ≤ Setup.risk n m δ (η/2) := hazard_nn _ _
  apply contract (fixed := allowance kind n m δ (η/2)) (by omega) (Nat.two_pow_pos _)
  intro v H f nf ok
  obtain ⟨y,init,zy,_,data⟩ := setup_spec (G := G) (b := 0) hn he zero_lt_one
    (covered kind hn m δ 1 (half_pos he)) rfl (initial_slice _)
  apply Tally.cpu place.left init
  obtain ⟨t,prep,zero,sys,count,radix⟩ := prepare_spec (src := src) zy data hw
  apply Tally.cpu place.right.left prep.within
  apply builder_spec (a := Laplacian.problem G 0 (precision 1)) (fun _ => le_rfl) hr hn
    (Low.closed_start G hr) allow zero sys count radix hw space place.right.right
  intro z F s rep path out
  obtain ⟨valid,mem⟩ := returned (src := src) out
  rw [show 0+(Flat.Block.cpu setupCode).size+(Flat.Block.cpu prepare).size+builder.size = code.size by
    simp [code,Flat.Block.size,add_assoc]]
  have le : z.1.draws ≤ Low.limit n m r := Low.draw_bound (G := G) (hr := hr) path
  have support : Rep G hr src.width z.1 (s.regs 7,s) :=
    ⟨path,F,rep,Laplacian.encoded G hr path.forget rep,mem⟩
  apply finish (z := z) nn _ _ (code.halt 7 fit valid) (nf z.1) (ok z.1 _ support)
  · have mul := Nat.mul_le_mul_left (246+2*Tally.unitTime src) le
    change 0+prefixTime n m δ (η/2) 1+(Laplacian.prepTime n+62)+work src n m r l z + 1 ≤ _
    unfold allowance buildPlan addTime factorPlan work
    change _ ≤ prefixTime n m δ (η/2) 1+(Laplacian.prepTime n+62+fixed src n m r+1)+
      overhead src n l+(228+2*Tally.unitTime src+18)*Low.limit n m r+7*z.2
    rw [show 228+2*Tally.unitTime src+18 = 246+2*Tally.unitTime src by omega]
    omega
  change 0+n*l+2*z.1.draws ≤ n*l+2*Low.limit n m r
  omega

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot
