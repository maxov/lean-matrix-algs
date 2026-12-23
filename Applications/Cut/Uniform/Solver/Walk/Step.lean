import Applications.Cut.Uniform.Solver.Walk.Fresh
import Algorithms.Matrix.Vector.Center

/-! One centered power step on a fixed walk. The solver-private
memory and current vector are the only mutable arrays. -/
noncomputable section
namespace UniformCut.RAM.Walk
open MatrixAlgorithms Kernel GraphAlgorithms GraphAlgorithms.Elim GraphAlgorithms.Elim.Incidence
open RAMLib RAMLib.Registers RAMLib.Online.Flat Conditioning CutCertificate
open Cslib.GenericRAM
variable {n m k p w v q r c a d : ℕ} {G : GraphAlgorithms.Graph n m} {b : Vec n}
    {s t : RAMLib.Online.Flat.Data 25} {words : Pool n m k}
local notation "P" => solverBits p 13

def columns (r c a d n : ℕ) : Refinement.Columns := ⟨r,c,a,d,d+n⟩

structure Fixed (G : GraphAlgorithms.Graph n m) (words : Pool n m k)
    (r c a q d p w v : ℕ) (s : RAMLib.Online.Flat.Data 25) : Prop where
  hn : 0 < n
  hw : Machine.Stream.Wide n m (logCopies n k) (solverBits p 13) k w
  room : d+n+n+25+2^w ≤ 2^v
  valid : WalkCall.Reusable G p 13 k (tickets G words)
  hr : r+m ≤ d
  hc : c+m ≤ d
  ha : a+m ≤ d
  hq : q+size n m k ≤ d
  rows : Indices (view regs s) r G.src
  cols : Indices (view regs s) c G.dst
  weights : Holds (view regs s) a G.weight
  ones : Holds (view regs s) d (1 : Vec n)
  table : ∀ i, s.mem (q+i.val) = .inl (words i).val

theorem Fixed.keep (h : Fixed G words r c a q d p w v s)
    (same : ∀ i, i < d+n → t.mem i = s.mem i) :
    Fixed G words r c a q d p w v t := by
  have hr := h.hr
  have hc := h.hc
  have ha := h.ha
  have hq := h.hq
  refine ⟨h.hn,h.hw,h.room,h.valid,hr,hc,ha,hq,?_,?_,?_,?_,?_⟩
  · exact fun i => (same (r+i.val) (by omega)).trans (h.rows i)
  · exact fun i => (same (c+i.val) (by omega)).trans (h.cols i)
  · exact fun i => (same (a+i.val) (by omega)).trans (h.weights i)
  · exact fun i => (same (d+i.val) (by omega)).trans (h.ones i)
  intro i
  have hi : i.val < size n m k := i.isLt
  exact (same (q+i.val) (by omega)).trans (h.table i)

def center (n p : ℕ) := rename regs (centerAt n p)

theorem center_spec (data : Holds (view regs s) d b) (one : 1 < 2^v) (fit : d+n < 2^v) :
    ∃ t, ExecWithin v (center n d) s t (14*n+17) ∧ Holds (view regs t) d (WalkCall.center b) ∧
      (∀ i, i < d ∨ d+n ≤ i → t.mem i = s.mem i) ∧ ∀ i, kept i → t.regs i = s.regs i := by
  obtain ⟨x,⟨j,hj,run⟩,out,fr⟩ := centerAt_spec one fit data
  have go : ExecWithin v (center n d) s (merge regs s x) (14*n+17) :=
    ⟨j,hj,Registers.exec regs run⟩
  refine ⟨_,go,?_,fr,?_⟩
  · intro i
    simpa [WalkCall.center,Tape.mean,total_finRange,view,merge] using out i
  intro i hi
  exact Frame.saved go i (by rcases hi with (rfl|rfl|rfl|rfl|rfl)|rfl|rfl <;> rfl)

def solveInto (r c a q d n m k p : ℕ) : CPU 25 :=
  .seq (call (columns r c a d n) q (d+n+n) n m k p)
    (rename RateLoop.locals (Readback.copy n (d+n)))

def solveIntoTime (n m k p : ℕ) := time n m k p + (7*n+7)

theorem solveInto_spec (h : Fixed G words r c a q d p w v s)
    (input : Holds (view regs s) (d+n) b)
    (norm : Spectral.dot (List.finRange n) b b ≤ ((2:ℝ)^(p*13))^2) :
    ∃ t, ExecWithin v (solveInto r c a q d n m k p) s t (solveIntoTime n m k p) ∧
      Holds (view regs t) (d+n) (Numerical.resolve G p w (tickets G words) b) ∧
      (∀ i, i < d+n ∨ d+n+n+25+2^w ≤ i → t.mem i = s.mem i) ∧
      ∀ i, kept i → t.regs i = s.regs i := by
  have space := h.room
  have hr := h.hr
  have hc := h.hc
  have ha := h.ha
  have hq := h.hq
  unfold size at hq
  have before : (columns r c a d n).Before n m (d+n+n) := by
    constructor <;> simp only [columns] <;> omega
  obtain ⟨x,solve,ret⟩ := call_spec (G := G) (p := p) (b := b) (words := words)
    (u := columns r c a d n) h.hn h.hw space ⟨h.rows,h.cols,h.weights,h.ones,input⟩
    before h.table (by omega) h.valid norm
  obtain ⟨j,ptr,lo,hi,vec⟩ := ret.vector
  obtain ⟨u,copy,out,_,_,fr⟩ := Readback.copy_spec (s := view RateLoop.locals x)
    (y := Numerical.resolve G p w (tickets G words) b) (p := d+n) (j := j)
    ptr vec (by omega) (by omega : j+(n+2) ≤ 2^v)
  let z := merge RateLoop.locals x u
  refine ⟨z,solve.seq (Registers.exec RateLoop.locals (x := x) copy).within,out,?_,?_⟩
  · exact fun i hi => (fr i (by omega)).trans (ret.frame i (by omega))
  intro i hi
  have fixed : ∀ j, kept j → ∀ l, RateLoop.locals l ≠ j := by unfold kept RateLoop.persistent; decide
  exact (Registers.other RateLoop.locals x u i (fixed i hi)).trans (ret.regs i hi)

def advance (r c a q d n m k p : ℕ) : CPU 25 :=
  .seq (solveInto r c a q d n m k p) (center n (d+n))

def stepTime (n m k p : ℕ) := solveIntoTime n m k p + (14*n+17)

theorem advance_spec (h : Fixed G words r c a q d p w v s)
    (input : Holds (view regs s) (d+n) b)
    (norm : Spectral.dot (List.finRange n) b b ≤ ((2:ℝ)^(p*13))^2) :
    ∃ t, ExecWithin v (advance r c a q d n m k p) s t (stepTime n m k p) ∧
      Holds (view regs t) (d+n) (WalkCall.center (Numerical.resolve G p w (tickets G words) b)) ∧
      (∀ i, i < d+n ∨ d+n+n+25+2^w ≤ i → t.mem i = s.mem i) ∧
      ∀ i, kept i → t.regs i = s.regs i := by
  have space := h.room
  have pos := Nat.two_pow_pos w
  obtain ⟨z,solve,out,fr,regs⟩ := solveInto_spec h input norm
  obtain ⟨t,run,val,rest,keep⟩ := center_spec (s := z) (d := d+n)
    (b := Numerical.resolve G p w (tickets G words) b) out (by omega : 1 < 2^v) (by omega)
  exact ⟨t,solve.seq run,val,fun i hi => (rest i (by omega)).trans (fr i hi),
    fun i hi => (keep i hi).trans (regs i hi)⟩

end UniformCut.RAM.Walk
