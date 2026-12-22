import Algorithms.Matrix.Vector.Arithmetic
import Algorithms.Machine.Rational.Block

/-! A rational dot product with arbitrary array locations for calls,
and the standard two-vector input for complete executions. -/
namespace MatrixAlgorithms.Rational
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic
open RAMLib.Algebraic.Rational MatrixAlgorithms.Vector
noncomputable section

variable {n w p q : ℕ}

def dot (a : PairInput ℚ) := dotProduct a.x a.y

def embed (a : PairInput ℚ) : PairInput :=
  ⟨a.n,fun i => a.x i,fun i => a.y i⟩

theorem embed_cells (a : PairInput ℚ) :
    Vector.pairEnc.encode (embed a) = ((Vector.pairEnc ℚ).encode a).map value := by
  change vectorEnc.encode (List.ofFn (fun i => (a.x i : ℝ))) ++
    vectorEnc.encode (List.ofFn (fun i => (a.y i : ℝ))) =
    (vector.encode (List.ofFn a.x) ++ vector.encode (List.ofFn a.y)).map value
  rw [List.map_append,vector_cast,vector_cast]

theorem dot_cast (a : PairInput ℚ) : Vector.inner (embed a) = (dot a : ℝ) := by
  simp [Vector.inner,embed,dot,dotProduct]

theorem dot_work :
    UniformComputableInOLogWord (Vector.pairEnc ℚ) scalar dot PairInput.n (· + 1) := by
  apply function embed embed_cells _ Vector.dot_work
  intro a
  rw [dot_cast]
  rfl

theorem dot_call (a : PairInput ℚ) {s : Data (ordered ℚ) 24}
    (one : s.regs 1 = .inl 1) (len : s.regs 2 = .inl a.n)
    (left : s.regs 4 = .inl p) (right : s.regs 5 = .inl q)
    (fit : a.n < 2^w) (hp : p+a.n ≤ 2^w) (hq : q+a.n ≤ 2^w)
    (hx : ∀ i, s.mem (p+i.val) = .inr (a.x i))
    (hy : ∀ i, s.mem (q+i.val) = .inr (a.y i)) :
    ∃ t, ExecWithin w (block Kernel.dot) s t (9*a.n+4) ∧
      t.regs 11 = .inr (dot a) ∧ t.mem = s.mem := by
  obtain ⟨d,run,out,_,mem⟩ := Kernel.dot_spec (s := data s) (x := (embed a).x)
    (y := (embed a).y) ⟨congrArg value one,congrArg value len⟩
    (congrArg value left) (congrArg value right) fit hp hq
    (fun i => congrArg value (hx i)) (fun i => congrArg value (hy i))
  obtain ⟨t,call,rfl⟩ := reflectWithin run
  change (data t).regs 11 = .inr (Vector.inner (embed a)) at out
  rw [dot_cast] at out
  rw [show 9*a.n+4 = 1+(1+(a.n*9+2)) by omega]
  exact ⟨t,call,injective out,funext fun i => injective (congrFun mem i)⟩

theorem dot_time (a : PairInput ℚ) (hw : Cslib.WordRAM.logWidth 8 a.n ≤ w) :
    ∃ t, ExecutesSlice w ((dotProgram.program 0).map lower)
      (.initList (.inl 0) ((Vector.pairEnc ℚ).encode a)) [.inr (dot a)] t ∧ t ≤ 9*a.n+11 := by
  have room := (space_of_width hw).2
  have fit : InputFits w (Vector.pairEnc.encode (embed a)) := by
    rw [embed_cells,inputFits]
    change InputFits w (vector.encode (List.ofFn a.x) ++ vector.encode (List.ofFn a.y))
    rw [vectorCells,vectorCells]
    constructor
    · simp; omega
    intro v h
    simp only [List.mem_append,List.mem_cons,List.mem_ofFn] at h
    rcases h with (rfl|⟨i,rfl⟩)|(rfl|⟨i,rfl⟩) <;> first | rfl | exact decide_eq_true (by omega)
  obtain ⟨t,h,le⟩ := Vector.dot_time.executesSlice
    (entry_init _ PairInput.n (embed a) _ hw fit) (lt_of_lt_of_le (by decide : dotProgram.size < 2^8)
      (Nat.pow_le_pow_right (by decide) (space_of_width hw).1))
  rw [embed_cells,dot_cast,encField_encode] at h
  exact ⟨t,slice_iff.mp h,le⟩

end
end MatrixAlgorithms.Rational
