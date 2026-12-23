import Applications.Cut.Uniform.Solver.RateLoop
import Algorithms.Laplacian.Variants.Grid.Request
import Algorithms.Matrix.Vector.Addresses

/-! Prepare a checked rate solve from the current occupation and
the resident system. Overwrite the occupation with its reciprocal.
The next checked output can reuse that buffer. -/
noncomputable section
namespace UniformCut.RAM.Assembly
open GraphAlgorithms GraphAlgorithms.Elim GraphAlgorithms.Elim.Incidence Machine
open MatrixAlgorithms Kernel RAMLib Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m w v g p r k j prec : ℕ} {s : D} {A : GraphAlgorithms.Graph n m} {α h : Vec n}

def multiplier (n j : ℕ) : ℚ :=
  (4*(RateLoop.rounds n : ℚ)-2*(j:ℚ)-1)/(4*(RateLoop.rounds n : ℚ))

def tolerance (n m : ℕ) : ℚ := (8*(m:ℚ))⁻¹ / (2*(RateLoop.rounds n:ℚ))

theorem tolerance_eq (n m : ℕ) : (tolerance n m : ℝ) = rateTarget n m := by
  unfold tolerance rateTarget
  push_cast
  rfl

theorem target_eq (α : Vec n) (j : ℕ) :
    (multiplier n j : ℝ) • α = SDD.target (RateLoop.rounds n) j α := by
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,multiplier,SDD.target]
  push_cast
  ring

def columns (m v p n : ℕ) : Refinement.Columns := ⟨1,COO.columns m,v,p,p+n⟩

def next (n p : ℕ) := p+n+n+25

def request (n m v g p j prec r k : ℕ) : Block :=
  .seq (invertInto n p p) <| .seq (scaleInto n g (p+n) (multiplier n j))
    (Stream.storeRequest (columns m v p n) n m prec r k (next n p) (tolerance n m))

def job (A : GraphAlgorithms.Graph n m) (α h : Vec n) (j prec r k : ℕ) :=
  Stream.checkedJob (systemInput A (fun i => (h i)⁻¹)
    (SDD.target (RateLoop.rounds n) j α) prec) (rateTarget n m) r k

structure Resident (A : GraphAlgorithms.Graph n m) (α : Vec n) (v g : ℕ) (s : D) : Prop where
  rows : Indices s 1 A.src
  cols : Indices s (COO.columns m) A.dst
  weights : Holds s v A.weight
  degree : Holds s g α

theorem request_spec (data : Resident A α v g s) (occ : Holds s p h)
    (edges : COO.columns m+m ≤ p) (hv : v+m ≤ p) (hg : g+n ≤ p)
    (hw : Stream.Wide n m r prec k w) (fit : next n p + Stream.frontSize n m < 2^w)
    (j : ℕ) :
    ∃ t, ExecWithin w (request n m v g p j prec r k) s t (21*m+34*n+77) ∧
      OutputsSlice t.mem (next n p) (job A α h j prec r k).front ∧
      (∀ i, i < p ∨ next n p + Stream.frontSize n m ≤ i → t.mem i = s.mem i) := by
  let a := systemInput A (fun i => (h i)⁻¹) (SDD.target (RateLoop.rounds n) j α) prec
  have low : 1+m ≤ p := by unfold COO.columns at edges; omega
  have one : 1 < 2^w := by unfold next at fit; omega
  have endAt : p+n+n < 2^w := by unfold next at fit; omega
  obtain ⟨d,inv,diagonal,keep⟩ := invertInto_spec occ one (by omega) (p := p)
    (by omega) (.inr le_rfl)
  have deg : Holds d g α := fun i => (keep _ (by omega)).trans (data.degree i)
  obtain ⟨e,mul,rhs,fr⟩ := scaleInto_spec deg one (by omega) endAt (.inl (by omega)) (multiplier n j)
  rw [target_eq] at rhs
  have before (i) (hi : i < p) : e.mem i = s.mem i :=
    (fr i (by omega)).trans (keep i (.inl hi))
  have input : (columns m v p n).Stored a e := by
    refine ⟨?_,?_,?_,?_,rhs⟩
    · exact fun i => (before (1+i.val) (by have hi : i.val < m := i.isLt; omega)).trans (data.rows i)
    · exact fun i => (before (COO.columns m+i.val) (by have hi : i.val < m := i.isLt; omega)).trans (data.cols i)
    · exact fun i => (before (v+i.val) (by have hi : i.val < m := i.isLt; omega)).trans (data.weights i)
    · exact fun i => (fr (p+i.val) (by have hi : i.val < n := i.isLt; omega)).trans (diagonal i)
  have safe : (columns m v p n).Before n m (next n p) := by
    constructor <;> simp only [columns,next] <;> omega
  obtain ⟨t,run,out,rest,_⟩ := Stream.storeRequest_spec input safe hw fit (tolerance n m)
  rw [tolerance_eq] at out
  have cost : 12*n+7+(8*n+8+(21*m+14*n+62)) ≤ 21*m+34*n+77 := by omega
  refine ⟨_,(inv.within.seq (mul.within.seq run)).mono cost,out,?_⟩
  intro i hi
  change i < p ∨ p+n+n+25 + Stream.frontSize n m ≤ i at hi
  rw [rest _ (by change i < p+n+n+25 ∨ p+n+n+25 + Stream.frontSize n m ≤ i; omega),
    fr _ (by omega),keep _ (by omega)]

end UniformCut.RAM.Assembly
