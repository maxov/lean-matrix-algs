import Algorithms.Cut.Uniform.Reference.Complete
import Algorithms.Graph.FairFlow.SignPhase
import Algorithms.Machine.Randomness.Online.Dispatch

/-! A program family indexed only by the two graph dimensions.
The hierarchy scale is computed from the graph during the sign phase.
All branches share the same saved data and word width. -/
noncomputable section
namespace UniformCut.RAM.Family
open GraphAlgorithms MatrixAlgorithms SparseTests Routing.Partitions Work RAMLib RAMLib.Registers
open RAMLib.Online RAMLib.Online.Flat GraphAlgorithms.Congestion.Network
variable (n m : ℕ)
local notation "N" => Fintype.card (Fin n)
local notation "M" => Fintype.card (Fin m)
local notation "E" => (Finset.univ : Finset (Fin m))

def largest (n : ℕ) := 13*bits n
def scales (n : ℕ) := Finset.range (largest n+1)
def rows (b : ℕ) := Compiler.rows (Fin n) (E) b
def scratch (b : ℕ) := max (rows n m b+(b+1)*N) (Owners.ceiling N M (b+1))
def space (b : ℕ) :=
  max (scratch n m b+(b+1)*N) (Compiler.reserved (Fin n) (E) b)

def base := max (COO.width m+Kruskal.space n m) ((scales n).sup (space n m))

def installAt (b p : ℕ) : CPU 25 :=
  let k := b+1
  let u := p+n+COO.width m
  let pack := rename (localReg 1) <|
    .seq (packRows N M k (rows n m b) (scratch n m b) (p+n))
      (.seq (Owners.choose N M k u) (Pricing.first N M k u))
  .seq (finishUsing (Compiler.builder (Fin n) (E) b)) <|
  .seq pack <| .seq (Numerical.Board.prepare N M k p) (Numerical.Board.submit N M k p)

def install (b : ℕ) := installAt n m b (base n m)

def branch (b : ℕ) : Flat.Block 25 :=
  .seq (.cpu (install n m b)) (Numerical.Board.play N M (b+1) (base n m))

def program : Flat.Block 25 :=
  .seq (signPhase (Hierarchy.stage (base n m))) (.dispatch 24 23 (branch n m) (largest n))

def required (b : ℕ) :=
  max (2^(inputWidth b N M)) (Numerical.Board.reserve N M (b+1) (base n m))

def limit := max (max ((program n m).size) (largest n+2))
  (max (savedEnd (base n m) n m) ((scales n).sup (required n m)))

def width := max (ticketWidth N) ((limit n m).log2+1)

theorem fits : limit n m < 2^width n m :=
  Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (le_max_right ..))

theorem wide : 2^1 < 2^width n m := by
  have high := (le_max_right _ _).trans_lt ((le_max_left ..).trans_lt (fits n m))
  change largest n+2 < 2^width n m at high
  omega

def source := signSource (width n m) (wide n m)

theorem program_fit : (program n m).size < 2^width n m :=
  (le_max_left ..).trans_lt ((le_max_left ..).trans_lt (fits n m))

theorem saved_fit : savedEnd (base n m) n m < 2^width n m :=
  (le_max_left ..).trans_lt ((le_max_right ..).trans_lt (fits n m))

theorem scale_fit : largest n+2 < 2^width n m :=
  (le_max_right ..).trans_lt ((le_max_left ..).trans_lt (fits n m))

theorem required_fit {b : ℕ} (le : b ≤ largest n) :
    inputWidth b N M ≤ width n m ∧ Numerical.Board.reserve N M (b+1) (base n m) < 2^width n m := by
  have lt : required n m b < 2^width n m := (Finset.le_sup (f := required n m)
    (show b ∈ scales n from Finset.mem_range.mpr (Nat.lt_succ_of_le le))).trans_lt
    ((le_max_right ..).trans_lt ((le_max_right ..).trans_lt (fits n m)))
  obtain ⟨x,y⟩ := max_lt_iff.mp lt
  exact ⟨le_of_not_gt fun h => x.not_ge (Nat.pow_le_pow_right (by decide) h.le),y⟩

end UniformCut.RAM.Family
