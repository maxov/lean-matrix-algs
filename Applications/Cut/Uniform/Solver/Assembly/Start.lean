import Applications.Cut.Uniform.Solver.Assembly.Request
import Applications.Cut.Uniform.Solver.Assembly.Preserve

/-! Start the occupation iteration at the all-ones vector. Rename
scratch registers away from the live price and incumbent registers. -/
noncomputable section
namespace UniformCut.RAM
open GraphAlgorithms GraphAlgorithms.Elim GraphAlgorithms.Elim.Incidence
open MatrixAlgorithms Kernel RAMLib RAMLib.Registers Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m q k w p r prec c : ℕ} {s : D} {T : Type}
    {b : Numerical.Board n m (Fin q) (Fin k)} {state : PricedState.State n m (Fin q) T}

namespace Numerical.Board
variable (b : Board n m (Fin q) (Fin k)) (state : PricedState.State n m (Fin q) T)

def rateSystem := PricedState.system b.G b.is b.ls b.owner b.t state (by
  intro e
  apply div_nonneg (sq_nonneg _)
  exact mul_nonneg (by unfold RealCut.ell RealCut.entropyScale; positivity) (b.price_nonneg state e))

def initialJob (prec r c : ℕ) :=
  Assembly.job (b.rateSystem state) (PricedState.degree b.G b.is b.ls b.owner b.t state)
    1 0 prec r c

end Numerical.Board

namespace Assembly

def scratchRegs : Fin 24 ↪ Fin 24 :=
  ((Equiv.swap 3 20).trans (Equiv.swap 8 21)).toEmbedding

def buffer (n m p : ℕ) := p+m+m+n
def front (n m p : ℕ) := next n (buffer n m p)
def bound (n m p : ℕ) := front n m p + Machine.Stream.frontSize n m

def start (n m p prec r c : ℕ) : Block :=
  rename scratchRegs <| .seq (fillAt n (buffer n m p) 1)
    (request n m (p+m) (p+m+m) (buffer n m p) 0 prec r c)

theorem start_spec (data : Output b state p s) (rows : Indices s 1 b.G.src)
    (cols : Indices s (COO.columns m) b.G.dst) (low : COO.columns m+m ≤ p)
    (hw : Machine.Stream.Wide n m r prec c w) (fit : bound n m p < 2^w) :
    ∃ t, ExecWithin w (start n m p prec r c) s t (21*m+38*n+85) ∧
      OutputsSlice t.mem (front n m p) (b.initialJob state prec r c).front ∧
      Preserved s t (buffer n m p) := by
  have small : buffer n m p+n < 2^w := by unfold bound front next at fit; omega
  have one : 1 < 2^w := by unfold buffer at small; unfold COO.columns at low; omega
  obtain ⟨d,init,ones,rest⟩ := fillAt_spec (view scratchRegs s) one small 1
  rw [Rat.cast_one] at ones
  have same (j) (hj : j < p+m+m+n) : d.mem j = s.mem j := rest j (.inl hj)
  have input : Resident (b.rateSystem state) (PricedState.degree b.G b.is b.ls b.owner b.t state)
      (p+m) (p+m+m) d := by
    refine ⟨?_,?_,?_,?_⟩
    · exact fun i => (same (1+i.val) (by unfold COO.columns at low; omega)).trans (rows i)
    · exact fun i => (same (COO.columns m+i.val) (by omega)).trans (cols i)
    · exact fun i => (same (p+m+i.val) (by omega)).trans (data.weights i)
    · exact fun i => (same (p+m+m+i.val) (by omega)).trans (data.degree i)
  obtain ⟨t,⟨j,cost,go⟩,out,fr⟩ := request_spec input ones (by unfold buffer; omega)
    (by unfold buffer; omega) le_rfl hw fit 0
  have run : ExecWithin w (start n m p prec r c) s (merge scratchRegs s t) (21*m+38*n+85) :=
    ⟨_,by omega,Registers.exec scratchRegs (x := s) (init.seq go)⟩
  exact ⟨_,run,out,Frame.saved run 3 (by rfl),Frame.saved run 8 (by rfl),
    Frame.saved run 17 (by rfl),Frame.saved run 18 (by rfl),Frame.saved run 19 (by rfl),
    fun i hi => (fr i (.inl hi)).trans (same i hi)⟩

end Assembly
end UniformCut.RAM
