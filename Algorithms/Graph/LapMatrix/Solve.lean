import Algorithms.Graph.LapMatrix.Input
import Algorithms.Matrix.Elimination.SolveWork

namespace GraphAlgorithms.LapMatrix
open MatrixAlgorithms MatrixAlgorithms.Dense MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n m w r c v q p : ℕ} {G : Graph n m} {x : Vec n} {s t : D}

/-- A system represented by the graph, diagonal and right-hand side.
No dense matrix or inverse is part of the input. -/
structure System extends Request where
  b : Vec n

def sysEnc : ValueEncoding real System :=
  (encProd enc vectorEnc).comap (fun a => (a.toRequest,List.ofFn a.b)) (by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    obtain ⟨rfl,e⟩ := Prod.mk.inj h
    exact congrArg (System.mk a) (List.ofFn_injective e))

def System.A (a : System) := Matrix.diagonal a.x + a.G.lap
def System.solution (a : System) := a.A⁻¹ *ᵥ a.b
def System.result (a : System) := List.ofFn a.solution
def System.size (a : System) := a.n^3+a.m

def solve : Block := .seq (prepare false) Elimination.solve
def solveTime (n m : ℕ) := 48*n^3+41*n^2+38*n+62*m+73

abbrev space (n : ℕ) := n*n+Elimination.scratch n+1
def ready : Rep real 24 System := fun w a s => s.regs 0 = .inl 0 ∧
  OutputsSlice s.mem 0 (sysEnc.encode a) ∧ start false a.n a.m + space a.n < 2^w

variable {a : System}

theorem system_slices (data : OutputsSlice s.mem 0 (sysEnc.encode a)) :
    OutputsSlice s.mem 0 (enc.encode a.toRequest) ∧ Holds s (rhs false a.n a.m) a.b := by
  obtain ⟨mat,vec⟩ := MatrixAlgorithms.split (l := enc.encode a.toRequest)
    (r := vectorEnc.encode (List.ofFn a.b)) data
  rw [length,zero_add] at vec
  exact ⟨mat,(vector_slice.mp vec).2⟩

theorem solve_spec (h : ready w a s) :
    ∃ t, Exec w solve s t (solveTime a.n a.m) ∧
      slice 16 vectorEnc w a.result t ∧
      Holds t (destInv false a.n a.m) (flat a.A⁻¹) ∧
      Outside s t (start false a.n a.m) (space a.n) := by
  obtain ⟨zero,data,room⟩ := h
  obtain ⟨input,b⟩ := system_slices data
  unfold space Elimination.scratch at room
  have off : start false a.n a.m = rhs false a.n a.m+a.n := rfl
  have eq : destInv false a.n a.m = start false a.n a.m+a.n*a.n := rfl
  obtain ⟨d,init,args,ptr,mat,frame⟩ := prepare_spec false zero input
    (by omega : destInv false a.n a.m < 2^w)
  have sp : Elimination.Space w a.n (start false a.n a.m) (destInv false a.n a.m) :=
    ⟨le_rfl,by unfold Elimination.scratch; omega⟩
  have endPtr : Elimination.colBase (destInv false a.n a.m) a.n + 1+a.n < 2^w := by
    unfold Elimination.colBase; omega
  obtain ⟨t,run,out,inv,rest⟩ := Elimination.solve_eq sp endPtr args ptr (by omega)
    (A := a.A) mat (x := a.b) (fun i => (frame _ (by omega)).trans (b i))
  rw [show solveTime a.n a.m = assembleTime false a.n a.m + Elimination.solveTime a.n by
    rw [Elimination.solve_polynomial]
    simp [assembleTime,cost,price,fillTime,solveTime]
    ring]
  refine ⟨_,init.seq run,out.answer endPtr,inv,?_⟩
  intro i hi
  unfold space at hi
  exact (rest _ (by omega)).trans (frame _ (by omega))

theorem solve_eq (unit : IsUnit a.A.det) (h : ready w a s) :
    ∃ t y, Exec w solve s t (solveTime a.n a.m) ∧
      slice 16 vectorEnc w (List.ofFn y) t ∧ a.A *ᵥ y = a.b ∧
      Outside s t (start false a.n a.m) (space a.n) := by
  obtain ⟨t,run,out,_,rest⟩ := solve_spec h
  exact ⟨_,a.solution,run,out,by
    rw [System.solution,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ unit,Matrix.one_mulVec],rest⟩

theorem init (hw : Cslib.WordRAM.logWidth 8 a.size ≤ w) :
    ready w a (initial (sysEnc.encode a)) := by
  refine ⟨rfl,initial_slice _,?_⟩
  have room := (space_of_width hw).2
  have terms := Elimination.cubic_terms a.n
  unfold System.size at room
  simp only [start,rhs,Bool.false_eq_true,↓reduceIte,stop,COO.width,COO.height,
    COO.weights,COO.columns,space,Elimination.scratch,← sq]
  omega

theorem solve_time : Realizes solve ready (slice 16 vectorEnc) System.result
    (fun a => solveTime a.n a.m) (fun s t => ∃ a : System, OutputsSlice s.mem 0 (sysEnc.encode a) ∧
      Outside s t (start false a.n a.m) (space a.n)) := by
  intro w a s h
  obtain ⟨t,run,out,_,rest⟩ := solve_spec h
  exact ⟨_,run.within,out,a,h.2.1,rest⟩

theorem solve_work :
    UniformComputableInOLogWord sysEnc vectorEnc System.result System.size (· + 1) := by
  apply solve_time.work (k := 8) (c := 127) (by decide) (by decide) (by decide)
    (fun _ _ hw _ => init hw)
  intro a
  unfold solveTime System.size
  have := Elimination.cubic_terms a.n
  omega

end
end GraphAlgorithms.LapMatrix
