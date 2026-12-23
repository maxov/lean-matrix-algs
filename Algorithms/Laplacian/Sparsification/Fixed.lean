import Algorithms.Laplacian.Sparsification.Program
import Algorithms.Laplacian.Resistance.Compile

/-! Specialize the shared graph compiler to the sparsification program.
Its output graph is in shared memory, so the compiled exit projects to
the same answer. -/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Machine
open MatrixAlgorithms RAMLib RAMLib.Online RAMLib.Online.Flat
open RAMLib.Parameters (time width)
variable {n m i r w : ℕ} {ε W : ℝ}

abbrev Driver := Resistance.Request.Driver

namespace Driver
variable (P : Driver r) (d : Dimensions)

def list := Resistance.Request.Driver.list P 21

def Compiled (i : ℕ) := Resistance.Request.Driver.Compiled P Dimensions.body i

theorem compile : ∃ r i, ∃ P : Driver r, P.Compiled i :=
  Resistance.Request.Driver.compile Dimensions.uniform

def clock (i : ℕ) (W : ℝ) := 15+(time d.size i*d.fuel W+time d.size i)

end Driver

export Resistance.Request (execute)

def Correct (code : Flat.Program r) (w T : ℕ) (G : Graph n m) (K Y : ℕ) (ε : ℝ) :=
  Resistance.Request.Checked code w T G K Y (Answer G (draws n m K Y) w ε) (7/K)

theorem Driver.correct (P : Driver r) (compiled : P.Compiled i)
    (d : Dimensions) (G : Graph d.n d.m) (space : d.Space w W)
    (wide : width d.size i ≤ w) (fit : P.code.size < 2^w) (h : G.PositiveConnected)
    (hn : 1 < d.n) (hk : 0 < d.K) (he : 0 < ε) (small : ε ≤ 1/2) (inv : 1/ε ≤ d.Y)
    (ratio : ∀ e, G.weight e ≤ W * G.unitWeight) :
    Correct P.list w (Driver.clock d i W) G d.K d.Y ε := by
  obtain ⟨two,vertices,cap,_⟩ := space.small
  exact Resistance.Request.Driver.correct P d G 21 (Answer G d.requested w ε) (d.fuel W)
    compiled vertices space.confidence space.accuracy cap space.code wide fit two
    (d.reference G space h hn hk he small inv ratio two)

end GraphAlgorithms.Graph.Sparsification.Machine
