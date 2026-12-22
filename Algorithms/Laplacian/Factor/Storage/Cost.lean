import Algorithms.Laplacian.Factor.Storage.Output.Results
import Algorithms.Matrix.Elimination.Inverse

/-! Pathwise and worst-case construction cost. The volume counts raw ticket
cells up to a constant factor, plus the input graph and split parameter. -/
namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

open Refinement (Problem cache number)
variable {w n m M r : ℕ} {s t : D} {a : Problem}
  {supply : Supply (a.n+1) ((a.m+a.n)*r)}

variable {G : Graph n m} {d : Vec n} {pos : ∀ i, 0 < d i} {hr : 0 < r}
  {z : Store (n+1)}

def fixed (n m r : ℕ) :=
  initTime n m r + 38*((m+n)*r) + n*(Pool.Machine.fee n+60) + 2 + 21*n + 7*n + 53

theorem budget_le_nonneg {nn : ∀ i, 0 ≤ d i} (path : Path (Elim.active n) (Elim.setupNonneg G d nn r hr) z) :
    budget n m r z ≤ fixed n m r + (rate ((m+n)*r)+109)*z.draws := by
  have h := path.budget _ (split_size (Schur.grounded G d nn) r hr)
  simp only [Elim.setupNonneg,initial,zero_add,zero_mul,add_zero,active_card] at h
  unfold budget pathTime loopTime credit fixed
  rw [Nat.add_mul (rate _) 109,Nat.mul_comm (rate _)]
  omega

theorem budget_le (path : Path (Elim.active n) (Elim.setup G d pos r hr) z) :
    budget n m r z ≤ fixed n m r + (rate ((m+n)*r)+109)*z.draws :=
  budget_le_nonneg (nn := fun i => (pos i).le) path

theorem draws_le {a z : Store n} {V : Finset (Fin n)} (path : Path V a z)
    (le : a.edges.length ≤ M) : z.draws ≤ a.draws+V.card*M := by
  induction path with
  | stop => simp
  | @step V s z k hk t _ ih =>
    have h := ih (step_size le k t)
    have b := fits k le
    have eq : V.card = (V.erase k).card + 1 := (Finset.card_erase_add_one hk).symm
    change z.draws ≤ s.draws + degree s.edges k + _ at h
    rw [eq,Nat.succ_mul]
    omega

def volume (n m r : ℕ) := (n+1)*((m+n)*r)+n+m+r+1
def extent (b : Request) := volume b.n b.m b.r

theorem width (a : Problem) (r : ℕ)
    (hw : Cslib.WordRAM.logWidth 8 (volume a.n a.m r) ≤ w) :
    r < 2^w ∧ (arena a r).high < 2^w := by
  let u := volume a.n a.m r
  let M := (a.m+a.n)*r
  let B := (a.n+1)*M
  have low : M ≤ B := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have size : u = B+a.n+a.m+r+1 := rfl
  have sq : (a.n+1)*B ≤ u*u := Nat.mul_le_mul (by omega) (by omega)
  have hi := Elimination.square_space hw
  change 64*(u+1)^2 ≤ 2^w at hi
  rw [show (u+1)^2 = u*u+2*u+1 by ring] at hi
  have off : (arena a r).tickets = 3*a.m+2*a.n+8 := by
    simp only [arena,cache,number,LapMatrix.start,LapMatrix.rhs,Bool.false_eq_true,↓reduceIte,
      LapMatrix.stop,COO.width,COO.height,COO.weights,COO.columns]
    omega
  have addr : (arena a r).high = (arena a r).tickets+(a.n+1)+B+B+(a.n+1)+(a.n+1)+(a.n+1)+
      (a.n+1)*B+(a.n+1)*B+M+M+1+B+B+B+(a.n+1)+4*M+3 := rfl
  rw [addr]
  constructor <;> omega

def workBound (u : ℕ) := u*(1+Nat.clog 2 u)

theorem worst (path : Path (Elim.active n) (Elim.setup G d pos r hr) z) :
    budget n m r z + 1 ≤ 600*workBound (volume n m r) := by
  let M := (m+n)*r
  let u := volume n m r
  have eq : u = (n+1)*M+n+m+r+1 := rfl
  rw [Nat.succ_mul] at eq
  have cap := draws_le path (split_size (Schur.grounded G d (fun i => (pos i).le)) r hr)
  simp only [Elim.setup,initial,zero_add,active_card] at cap
  change z.draws ≤ n*M at cap
  have ln := Nat.mul_le_mul (by omega : n ≤ u) (Nat.clog_monotone 2 (by omega : n ≤ u))
  have lm := Nat.mul_le_mul (by omega : z.draws ≤ u) (Nat.clog_monotone 2 (by omega : M ≤ u))
  have h := budget_le path
  change budget n m r z ≤ fixed n m r + (rate M+109)*z.draws at h
  unfold fixed initTime Pool.Machine.fee rate at h
  rw [show (m+n)*(17+27*r) = 17*(m+n)+27*M by unfold M; ring,
    show n*(10*Nat.clog 2 n+13+60) = 10*(n*Nat.clog 2 n)+73*n by ring,
    show (87+62*Nat.clog 2 M+109)*z.draws =
      196*z.draws+62*(z.draws*Nat.clog 2 M) by ring] at h
  change budget n m r z+1 ≤ 600*(u*(1+Nat.clog 2 u))
  rw [Nat.mul_add u,Nat.mul_one]
  unfold M at *
  omega

theorem work : UniformSearchComputableInOLogWord enc resultEnc (fun _ => True)
    solution extent workBound := by
  apply computes.work (k := 12) (c := 600) (by decide) (by decide) (by decide)
  · intro b w _ hw _
    exact ⟨rfl,width _ _ ((Nat.mul_le_mul_right _ (by decide : 8 ≤ 12)).trans hw)⟩
  intro b _
  exact worst (outcome_path b.G b.x b.pos b.positive b.supply)

end
end GraphAlgorithms.Elim.Incidence.Machine
