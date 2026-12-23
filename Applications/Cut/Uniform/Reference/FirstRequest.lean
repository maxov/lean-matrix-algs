import Applications.Cut.Uniform.Reference.RateInputs
import Applications.Cut.Uniform.SparseTests.Pricing.Update
import Applications.Cut.Uniform.Solver.Assembly.Start
import Applications.Cut.Uniform.Solver.Walk.Fresh

/-! Use the same precision, ticket count and tolerance as the
numerical controller. The checked solver's input precedes its random pool. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open GraphAlgorithms GraphAlgorithms.Elim MatrixAlgorithms RAMLib RAMLib.Registers RAMLib.Online.Flat
open SparseTests Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m k q w p : ℕ} {y : Exit 25} {b : Board n m (Fin q) (Fin k)}

def tickets (n : ℕ) := Adaptive.confidence n Work.onlineExponent 5
def copies (n : ℕ) := logCopies n (tickets n)
def precision (n : ℕ) := Conditioning.solverBits (Work.precision n Work.onlineExponent 5) 13

def submit (n m k p : ℕ) :=
  rename (localReg 1) <| Assembly.start n m (rateBase n m k p) (precision n) (copies n) (tickets n)

def walkAt (n m k p : ℕ) := Assembly.buffer n m (rateBase n m k p)+n
def poolAt (n m k p : ℕ) := walkAt n m k p+m
def diagonalAt (n m k p : ℕ) :=
  Walk.endAt (poolAt n m k p) n m (tickets n) (Work.precision n Work.onlineExponent 5)

def walkSolver (n m k p : ℕ) := diagonalAt n m k p+n+n

def sampleBase (n m k p : ℕ) := walkSolver n m k p+25+2^ticketWidth n

def updateBase (n m k p : ℕ) := sampleBase n m k p+24+2^ticketWidth n

def reserve (n m k p : ℕ) :=
  max (Assembly.bound n m (rateBase n m k p))
    (max (Assembly.front n m (rateBase n m k p)+2^ticketWidth n)
      (updateBase n m k p+24+2^Pricing.updateBits n m k))

theorem rate_room (fit : reserve n m k p < 2^w) :
    rateBase n m k p + m + m + n < 2^w := by
  have room := (max_lt_iff.mp fit).1
  unfold Assembly.bound Assembly.front Assembly.next Assembly.buffer at room
  omega

theorem update_room (fit : reserve n m k p < 2^w) :
    updateBase n m k p+24+2^Pricing.updateBits n m k < 2^w :=
  (max_lt_iff.mp (max_lt_iff.mp fit).2).2

theorem sample_room (fit : reserve n m k p < 2^w) :
    sampleBase n m k p+24+2^ticketWidth n < 2^w := by
  have room := update_room fit
  unfold updateBase at room
  have pos := Nat.two_pow_pos (Pricing.updateBits n m k)
  omega

theorem solver_room (fit : reserve n m k p < 2^w) :
    walkSolver n m k p+25+2^ticketWidth n < 2^w := by
  have room := sample_room fit
  unfold sampleBase at room
  have pos := Nat.two_pow_pos (ticketWidth n)
  omega

structure Loaded (p w : ℕ) (y : Exit 25) (b : Board n m (Fin q) (Fin k))
    : Prop extends Ready p w y b where
  wide : ticketWidth n ≤ w
  fit : reserve n m k p < 2^w
  input : OutputsSlice y.2.mem (Assembly.front n m (rateBase n m k p))
    (b.initialJob (b.startState ne) (precision n) (copies n) (tickets n)).front

theorem Ready.keep {z : Exit 25} (h : Ready p w y b) (ret : z.1 = z.2.regs 8)
    (fr : Assembly.Preserved (view (localReg 1) y.2) (view (localReg 1) z.2)
      (rateBase n m k p+m+m+n)) : Ready p w z b := by
  let a := rateBase n m k p
  have keep (j) (hj : j < a+m+m+n) : z.2.mem j = y.2.mem j := fr.low j hj
  have live : Live p w z b := h.toLive.keep h.space ret
    { fr with low := fun j hj => keep j (by change j < a at hj; omega) }
  refine ⟨live,h.ne,h.space,h.room,?_⟩
  exact ⟨fun i => (keep (a+i.val) (by omega)).trans (h.arrays.scaled i),
    fun i => (keep (a+m+i.val) (by omega)).trans (h.arrays.weights i),
    fun i => (keep (a+m+m+i.val) (by omega)).trans (h.arrays.degree i)⟩

theorem submit_spec {T : Type} {a : PricedState.State n m (Fin q) T}
    (packed : Owners.Packed w (Owners.input b.G b.owner) (view (localReg 1) y.2))
    (arrays : Assembly.Output b a (rateBase n m k p) (view (localReg 1) y.2))
    (wide : ticketWidth n ≤ w) (fit : reserve n m k p < 2^w) :
    ∃ d, ExecWithin w (Board.submit n m k p) y.2 d (21*m+38*n+85) ∧
      OutputsSlice d.mem (Assembly.front n m (rateBase n m k p))
        (b.initialJob a (precision n) (copies n) (tickets n)).front ∧
      Assembly.Preserved (view (localReg 1) y.2) (view (localReg 1) d)
        (rateBase n m k p+m+m+n) := by
  let a := rateBase n m k p
  have density : m ≤ n^2 := by simpa using b.cert.length_bound
  have hw : Incidence.Machine.Stream.Wide n m (copies n) (precision n) (tickets n) w :=
    Nat.le_trans (stream_width b.hn density) wide
  have low : COO.columns m+m ≤ a := by
    have pow := Nat.two_pow_pos (Pricing.privateBits n m k)
    unfold a rateBase Pricing.upper Pricing.arena COO.width COO.height COO.weights
    omega
  obtain ⟨t,go,out,fr⟩ := Assembly.start_spec arrays packed.table.row
    packed.table.col low hw (max_lt_iff.mp fit).1
  obtain ⟨d,run,eq,_⟩ := invokeWithin (x := y.2) (Nat.le_add_right 24 1) go
  subst t
  exact ⟨d,run,out,fr⟩

theorem Ready.submit (h : Ready p w y b) (wide : ticketWidth n ≤ w)
    (fit : reserve n m k p < 2^w) :
    ∃ z : Exit 25, ExecWithin w (Board.submit n m k p) y.2 z.2 (21*m+38*n+85) ∧
      z.1 = y.1 ∧ Loaded p w z b := by
  obtain ⟨d,run,out,fr⟩ := submit_spec (y := y) h.result.packed h.arrays wide fit
  let z : Exit 25 := (d.regs 8,d)
  exact ⟨z,run,fr.index.trans h.ret.symm,h.keep rfl fr,wide,fit,out⟩

end UniformCut.RAM.Numerical.Board

namespace UniformCut.RAM.Hierarchy
open GraphAlgorithms RAMLib.Online.Flat Cslib.GenericRAM
variable {n m w p : ℕ} {G : GraphAlgorithms.Graph n m} {H : Congestion.Network (Fin n) (Fin m)}
    {edges : ∀ e, G.src e ≠ G.dst e} {hn : 2 ≤ n}
    {conn : Network.Connected (List.finRange m) G.src G.dst}
    {t : ℝ} {F : Sides.Side ℝ (List.finRange n)}
    {cert : Clipping.Certificate (List.finRange n) (List.finRange m) G.src G.dst G.weight t F}
    {ps : List (Fin n → Fin n)} {loss : ℝ} {y : Exit 25}
local notation "N" => Fintype.card (Fin n)
local notation "M" => Fintype.card (Fin m)

theorem loaded (out : Packed G H w t p ps y) (safe : bufferEnd H ≤ p)
    (wide : ticketWidth N ≤ w)
    (room : Numerical.Board.reserve N M (H.autoBits+1) p < 2^w)
    (h : NumericalLayout G edges hn conn cert ps loss (Numerical.Board.Live p w y)) :
    ∃ z : Exit 25, ExecWithin w
      (.seq (Numerical.Board.prepare N M (H.autoBits+1) p) (Numerical.Board.submit N M (H.autoBits+1) p))
      y.2 z.2 (Assembly.time N M+4+(21*M+38*N+85)) ∧ z.1 = y.1 ∧ z.1 = z.2.regs 8 ∧
      NumericalLayout G edges hn conn cert ps loss (Numerical.Board.Loaded p w z) := by
  obtain ⟨d,prep,reg,_,layout⟩ :=
    ready out safe (Numerical.Board.rate_room room) h
  obtain ⟨cost,cap,solver,probe,lay,lo,good,input⟩ := layout
  have eq := out.1
  rw [← eq] at room
  obtain ⟨z,go,key,hz⟩ := input.submit wide room
  rw [eq] at go
  exact ⟨_,prep.seq go,key.trans reg,hz.ret,cost,cap,solver,probe,lay,lo,good,hz⟩

end UniformCut.RAM.Hierarchy
