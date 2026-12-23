import Algorithms.Laplacian.Solve.Shift
import Algorithms.Graph.LapMatrix.Solve
import Algorithms.Solvers.Factorization.Work
import Algorithms.Solvers.Preconditioning.Prepared

namespace GraphAlgorithms.Refinement
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open MatrixAlgorithms.SparseFactor MatrixAlgorithms.Preconditioned
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {w n m p q u : ℕ} {s t : D}

/-- Three graph arrays, the shifts, the RHS and the number of requested bits. -/
structure Problem extends LapMatrix.System where
  bits : ℕ

def enc : ValueEncoding real Problem :=
  (encProd LapMatrix.sysEnc encWord).comap (fun a => (a.toSystem,a.bits))
    (by rintro ⟨a,i⟩ ⟨b,j⟩ h; obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; rfl)

variable (a : Problem)

abbrev number (a : Problem) := LapMatrix.start false a.n a.m
abbrev cache (a : Problem) := number a+1

theorem size : (enc.encode a).length = cache a := by
  change ((LapMatrix.enc.encode a.toRequest ++ vectorEnc.encode (List.ofFn a.b)) ++
    [Sum.inl (β := ℝ) a.bits]).length = _
  rw [List.length_append,List.length_append,LapMatrix.length,vector_length]
  change LapMatrix.stop a.n a.m+(a.n+1)+1 = LapMatrix.stop a.n a.m+1+a.n+1
  omega

theorem unpack (data : OutputsSlice s.mem 0 (enc.encode a)) :
    OutputsSlice s.mem 0 (LapMatrix.enc.encode a.toRequest) ∧
    Holds s (LapMatrix.rhs false a.n a.m) a.b ∧ s.mem (number a) = .inl a.bits := by
  obtain ⟨system,num⟩ := MatrixAlgorithms.split (l := LapMatrix.sysEnc.encode a.toSystem)
    (r := [Sum.inl (β := ℝ) a.bits]) data
  have len := size a
  change (LapMatrix.sysEnc.encode a.toSystem ++ [Sum.inl (β := ℝ) a.bits]).length = number a + 1 at len
  have off : (LapMatrix.sysEnc.encode a.toSystem).length = number a := by simpa using len
  rw [off,zero_add,outputsSlice_cons] at num
  exact ⟨(LapMatrix.system_slices system).1,(LapMatrix.system_slices system).2,num.1⟩

def task (F : Raw a.n a.n) : Preconditioned.Input Edges.Shift Raw :=
  ⟨a.n,⟨⟨rfl,a.m,a.G⟩,a.x⟩,F,0,a.b,1,4*a.bits⟩

def answer (F : Raw a.n a.n) : Vec a.n :=
  Preconditioned.iterate Edges.shiftedLap family (task a F) (4*a.bits)

theorem answer_eq (F : Factor a.n) :
    answer a F.raw = SparseFactor.iterate F a.A a.b (4*a.bits) :=
  factor_iterate Edges.shiftedLap (task a F.raw) a.A F rfl rfl rfl rfl _

theorem answer_congr {F H : Raw a.n a.n}
    (same : SparseFactor.run F.ops = SparseFactor.run H.ops) (pivots : F.pivot = H.pivot) :
    answer a F = answer a H := by
  have eq : family.action F = family.action H := action_congr same pivots
  unfold answer Preconditioned.iterate
  simp only [task, eq]

def stepCost (n m z : ℕ) := 58*n+38*m+34*z+77

theorem loop_bound (F : Raw a.n a.n) :
    fees Edges.shiftedLap family (task a F) ≤ 4*a.bits*stepCost a.n a.m F.ops.length := by
  have h := envelope Edges.shiftedLap family (task a F) (17*a.n+38*a.m+24)
    (34*F.ops.length+20*a.n+30) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  unfold budget at h
  apply (Nat.le_of_add_le_add_right h).trans
  change 4*a.bits*(_+_+21*a.n+23) ≤ _
  unfold stepCost
  exact le_of_eq (by ring)

/-- A raw factor may include zero pivots. Execution and its time bound
do not require any spectral condition. -/
def packed (F : Raw a.n a.n) := cellsEnc.encode (cells F.ops F.pivot)

theorem packed_length (F : Raw a.n a.n) :
    (packed a F).length = 3*F.ops.length+a.n+4+1 := by
  rw [packed,cells_encode,List.length_cons,cells_length]

structure Given extends Problem where
  factor : Raw n n

def supplied : ValueEncoding real Given :=
  (encProd enc cellsEnc).comap (fun x => (x.toProblem,cells x.factor.ops x.factor.pivot)) (by
    rintro ⟨a,f⟩ ⟨b,g⟩ h
    obtain ⟨rfl,eq⟩ := Prod.mk.inj h
    have same : f = g := family.inj eq
    rw [same])

theorem split_given (x : Given) (data : OutputsSlice s.mem 0 (supplied.encode x)) :
    OutputsSlice s.mem 0 (enc.encode x.toProblem) ∧
    OutputsSlice s.mem (cache x.toProblem) (packed x.toProblem x.factor) := by
  obtain ⟨sys,store⟩ := MatrixAlgorithms.split (l := enc.encode x.toProblem)
    (r := packed x.toProblem x.factor) data
  rw [size,zero_add] at store
  exact ⟨sys,store⟩

end
end GraphAlgorithms.Refinement
