import Algorithms.Graph.Electrical.Probe.Table

/-! All entries of the rectangular probe table, with one setup and
one multiplication. The cost includes producing the table in edge order. -/
namespace GraphAlgorithms.Electrical.Probe
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section
variable {n m q w p : ℕ} {s t : D} {G : Graph n m} {A Y : Mat q n} {c : Vec m}

def program : Block := .seq solveBatch publish

def answer (a : Input) : Dense.Table :=
  ⟨a.m,a.q,readings a.G (a.A * P a.G) a.c⟩

def time (n m q : ℕ) :=
  48*n^3+27*n^2+33*n+62*m+4*(q*n)+20*(q*n*n)+31*(m*q)+123

def size (a : Input) := a.n^3+a.m+a.q*a.n*a.n+a.m*a.q+a.q+1

theorem area (n q : ℕ) : q*n ≤ q*n*n := by
  cases n with
  | zero => simp
  | succ n => exact Nat.le_mul_of_pos_right _ (by omega)

theorem ready (a : Input) (hw : Cslib.WordRAM.logWidth 10 (size a) ≤ w) :
    10 ≤ w ∧ Space a.n a.m a.q w := by
  have small : Cslib.WordRAM.logWidth 8 (size a) ≤ w :=
    (Nat.mul_le_mul_right _ (by decide : 8 ≤ 10)).trans hw
  have room := (space_of_width small).2
  have terms := Elimination.cubic_terms a.n
  have le := area a.n a.q
  unfold size at room
  refine ⟨(Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hw,by omega,?_,by omega,?_⟩
  all_goals
    simp only [result,solved,inv,start,caps,data,COO.height,COO.weights,COO.columns,
      Elimination.scratch,← sq]
    omega

theorem path : Realizes program
    (fun w a s => s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 (enc.encode a) ∧ Space a.n a.m a.q w)
    (slice 16 tableEnc) answer (fun a => time a.n a.m a.q) (fun _ t => ∃ p, t.regs 16 = .inl p) := by
  rintro w ⟨n,m,q,hq,G,A,c⟩ s ⟨zero,data,space⟩
  obtain ⟨d,start,h⟩ := solve_spec hq zero (unpack (G := G) (A := A) (c := c) (h := hq) data) space
  obtain ⟨t,run,out⟩ := publish_spec h space
  have price : solveTime n m q + (16+(6+(1+(m*q*31+2)))) = time n m q := by
    simp only [solveTime,setupTime,LapMatrix.cost,LapMatrix.fillTime,Elimination.invTime,time,
      ite_true]; ring
  exact ⟨_,(start.seq run).within.mono price.le,out,_,out.choose_spec.1⟩

theorem execute (a : Input) (hw : Cslib.WordRAM.logWidth 10 (size a) ≤ w) :
    ∃ j, ExecutesSlice (M := real) w (program.program 16)
      (.initList (.inl 0) (enc.encode a)) (tableEnc.encode (answer a)) j ∧
        j ≤ time a.n a.m a.q + 1 :=
  path.executesSlice (a := a) ⟨rfl,initial_slice _,(ready a hw).2⟩
    ((by decide : program.size < 2^10).trans_le
      (Nat.pow_le_pow_right (by decide) (ready a hw).1))

theorem work : UniformComputableInOLogWord enc tableEnc answer size id := by
  apply path.work (k := 10) (c := 124) (by decide) (by decide) (by decide)
  · exact fun a w hw _ => ⟨rfl,initial_slice _,(ready a hw).2⟩
  intro a
  have terms := Elimination.cubic_terms a.n
  have le := area a.n a.q
  unfold time size id
  omega

end
end GraphAlgorithms.Electrical.Probe
