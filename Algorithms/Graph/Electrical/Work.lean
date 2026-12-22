import Algorithms.Graph.Electrical.Result

namespace GraphAlgorithms.Electrical
open MatrixAlgorithms MatrixAlgorithms.Kernel LapMatrix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n m w p : ℕ} {s t : D} {G : Graph n m} {x y : Vec n} {S : Finset (Fin n)}

namespace ShiftedSolver

variable (B : ShiftedSolver)

def ret (n m : ℕ) := LapMatrix.stop n m + B.cache n m
def extent (n m : ℕ) := mass (B.ret n m) n m + 1 + B.extra n m
def response : Block := .seq B.call measure
def responseCost (n m : ℕ) := B.callCost n m + (17*m+10*n+28)
def program : Block := .seq B.setup B.response
def time (n m : ℕ) := B.setupCost n m + B.responseCost n m

theorem response_spec (zero : s.regs 0 = .inl 0) (data : stored G (Cut.indicator S) s)
    (ready : B.ready G s) (room : B.extent n m < 2^w) :
    ∃ t, ExecWithin w B.response s t (B.responseCost n m) ∧ t.regs 0 = .inl 0 ∧
      stored G (Cut.indicator S) t ∧ B.ready G t ∧ Measured G S (B.ret n m) t := by
  obtain ⟨d,y,call,z,h,g,voltage,sol⟩ := B.call_spec zero data ready room
  rw [unique G sol] at voltage
  have sep : LapMatrix.stop n m ≤ B.ret n m := Nat.le_add_right _ _
  unfold extent at room
  obtain ⟨t,run,r,out,frame⟩ := measure_spec z h (p := B.ret n m) voltage sep
    (by omega : mass (B.ret n m) n m < 2^w)
  refine ⟨_,call.seq run,r,keepSlice h ?_,B.stable g ?_,out⟩
  · intro i hi
    rw [length] at hi
    change i < LapMatrix.stop n m at hi
    exact frame _ (.inl (by unfold flow; omega))
  · intro i _ hi
    change i < B.ret n m at hi
    exact frame _ (.inl (by unfold flow; omega))

theorem program_spec (zero : s.regs 0 = .inl 0) (data : stored G (Cut.indicator S) s)
    (room : B.extent n m < 2^w) :
    ∃ t, ExecWithin w B.program s t (B.time n m) ∧ t.regs 0 = .inl 0 ∧
      stored G (Cut.indicator S) t ∧ B.ready G t ∧ Measured G S (B.ret n m) t := by
  obtain ⟨d,setup,z,h,g⟩ := B.setup_spec zero data room
  obtain ⟨t,run,post⟩ := B.response_spec z h g room
  exact ⟨_,setup.seq run,post⟩

def input : Rep real 24 Instance := fun w a s =>
  s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 (inputEnc.encode a) ∧ B.extent a.n a.m < 2^w

theorem computes : Realizes B.program B.input (slice 16 outputEnc) answer
    (fun a => B.time a.n a.m) (fun s t => ∃ a : Instance, OutputsSlice s.mem 0 (inputEnc.encode a) ∧
      stored a.graph (Cut.indicator a.side) t ∧ B.ready a.graph t) := by
  rintro w a s ⟨zero,data,room⟩
  obtain ⟨t,run,_,h,g,out⟩ := B.program_spec (G := a.graph) (S := a.side) zero data room
  unfold extent at room
  exact ⟨_,run,out.result (by omega),a,data,h,g⟩

def size (a : Instance) := B.setupCost a.n a.m + B.callCost a.n a.m + a.n + a.m + 1

theorem solver_bound : UniformComputableInO inputEnc outputEnc answer B.size id
    (fun a w => Cslib.WordRAM.logWidth (8+B.program.size) (B.extent a.n a.m) ≤ w) := by
  apply B.computes.workAt (c := 29) (k := 8+B.program.size)
    (extent := fun a => B.extent a.n a.m)
    (lt_of_lt_of_le (show B.program.size < 2^B.program.size from Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right (by decide) (by omega))) (by decide)
  · intro a w hw _
    have width : Cslib.WordRAM.logWidth 8 (B.extent a.n a.m) ≤ w :=
      (Nat.mul_le_mul_right _ (Nat.le_add_right 8 B.program.size)).trans hw
    exact ⟨rfl,initial_slice _,by have := (space_of_width width).2; omega⟩
  · intro a
    change B.time a.n a.m+1 ≤ 29*B.size a
    unfold time responseCost size
    omega

end ShiftedSolver

theorem dense_setup_cost (n m : ℕ) :
    dense.setupCost n m = 48*n^3+27*n^2+33*n+62*m+59 := by
  change Direct.setupCost n m = _
  simp [Direct.setupCost,assembleTime,price,cost,fillTime,Elimination.invTime]
  ring

theorem dense_response_cost (n m : ℕ) :
    dense.responseCost n m = 14*n^2+14*n+17*m+56 := by
  change Direct.callCost n m + (17*m+10*n+28) = _
  unfold Direct.callCost Elimination.queryTime
  ring

theorem dense_cost (n m : ℕ) : dense.time n m+1 =
    48*n^3+41*n^2+47*n+79*m+116 := by
  rw [ShiftedSolver.time,dense_setup_cost,dense_response_cost]
  ring

theorem dense_bound : UniformComputableInOLogWord inputEnc outputEnc answer
    (fun a => a.n^3+a.m) (· + 1) := by
  apply dense.computes.work (k := 10) (c := 136) (by decide) (by decide) (by decide)
  · intro a w hw _
    have hw' : Cslib.WordRAM.logWidth 8 (a.n^3+a.m) ≤ w :=
      (Nat.mul_le_mul_right _ (by decide : 8 ≤ 10)).trans hw
    have room := (space_of_width hw').2
    have small := Elimination.cubic_terms a.n
    refine ⟨rfl,initial_slice _,?_⟩
    change mass (Direct.ret a.n a.m) a.n a.m+1+a.n*a.n < 2^w
    unfold mass flow Direct.ret LapMatrix.stop COO.width COO.height COO.weights COO.columns
    rw [← sq]
    omega
  · intro a
    rw [dense_cost]
    have := Elimination.cubic_terms a.n
    omega

end
end GraphAlgorithms.Electrical
