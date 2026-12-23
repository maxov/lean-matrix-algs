import Algorithms.Graph.Queries.Transpose

/-! A schedule specifies the directions of the requests. Only the schedule
and dimensions determine the query code. The vectors come from memory.
Each answer is appended after the preceding answers. The last two vectors
of temporary space are reused by every transpose. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Queries
open MatrixAlgorithms Kernel Indexed RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (G : Network V E) {w p q r a x n k : ℕ} {s t : D}
local notation "N" => Fintype.card V
local notation "M" => Fintype.card E
local notation "enumV" => Fintype.equivFin V

inductive Direction
  | forward
  | transpose

/-- The transpose request supplies one vector per level. Only the first
k vectors are encoded, where k is the number of levels. -/
inductive Request (V : Type)
  | forward (d : V → ℝ)
  | transpose (y : ℕ → V → ℝ)

def Request.direction : Request V → Direction
  | .forward _ => .forward
  | .transpose _ => .transpose

def Request.input (k : ℕ) : Request V → Cells
  | .forward d => column d
  | .transpose y => rows k y

def answer (ps : List (V → V)) : Request V → Cells
  | .forward d => forwardCells G ps d
  | .transpose y => column (dual G ps y)

def Direction.read (n k : ℕ) : Direction → ℕ
  | .forward => n
  | .transpose => k*n

def Direction.write (n k : ℕ) : Direction → ℕ
  | .forward => k*n
  | .transpose => n

def Direction.time (n k : ℕ) : Direction → ℕ
  | .forward => k*(25*n+22)
  | .transpose => 4*n+8+k*(29*n+24)

def schedule (qs : List (Request V)) := qs.map Request.direction
def inputs (k : ℕ) (qs : List (Request V)) := qs.flatMap (Request.input k)
def answers (ps : List (V → V)) (qs : List (Request V)) := qs.flatMap (answer G ps)

def inputSize (n k : ℕ) (ds : List Direction) := (ds.map (Direction.read n k)).sum
def outputSize (n k : ℕ) (ds : List Direction) := (ds.map (Direction.write n k)).sum
def queryTime (n k : ℕ) (ds : List Direction) := (ds.map (Direction.time n k)).sum

omit [DecidableEq V] in
@[simp] theorem Request.input_length (z : Request V) :
    (z.input k).length = z.direction.read N k := by
  cases z <;> simp [input,direction,Direction.read]

@[simp] theorem answer_length (ps : List (V → V)) (z : Request V) :
    (answer G ps z).length = z.direction.write N ps.length := by
  cases z <;> simp [answer,Request.direction,Direction.write]

omit [DecidableEq V] in
@[simp] theorem inputs_length (qs : List (Request V)) :
    (inputs k qs).length = inputSize N k (schedule qs) := by
  induction qs <;> simp_all [inputs,inputSize,schedule]

@[simp] theorem answers_length (ps : List (V → V)) (qs : List (Request V)) :
    (answers G ps qs).length = outputSize N ps.length (schedule qs) := by
  induction qs <;> simp_all [answers,outputSize,schedule]

omit [DecidableEq V] in
theorem inputs_valid (qs : List (Request V)) (w k : ℕ) : Record.Valid w (inputs k qs) := by
  intro v hv
  obtain ⟨z,member,h⟩ := List.mem_flatMap.mp hv
  clear member hv qs
  cases z with
  | forward d => exact fieldCells_valid w _ v h
  | transpose y =>
    change v ∈ rows k y at h
    induction k generalizing y with
    | zero => simp [rows] at h
    | succ k ih =>
      rw [rows,List.mem_append] at h
      exact h.elim (fieldCells_valid w _ v) (ih _)

def applyOne (n k p q x a : ℕ) : Direction → Block
  | .forward => forward n x k p q a
  | .transpose => backward n a k p q x

variable {G} {ps : List (V → V)}

/-- The answer is the only new live data. Everything below the destination,
including the operator and the entire request sequence, is preserved. -/
theorem Stored.apply (h : Stored G ps p q x s) (z : Request V) (wide : 1 < 2^w)
    (data : OutputsSlice s.mem x (z.input ps.length))
    (src : x+z.direction.read N ps.length ≤ a)
    (room : a+z.direction.write N ps.length+N+N < 2^w) :
    ∃ t, ExecWithin w (applyOne N ps.length p q x a z.direction) s t
        (z.direction.time N ps.length) ∧
      OutputsSlice t.mem a (answer G ps z) ∧ ∀ j, j < a → t.mem j = s.mem j := by
  cases z with
  | forward d =>
    change a+ps.length*N+N+N < 2^w at room
    exact forward_spec G ps d wide h data src (by omega)
  | transpose y =>
    obtain ⟨u,run,out,low⟩ := backward_spec G ps y wide h data src room
    exact ⟨u,run,out.cells,low⟩

def batch (n k p q : ℕ) : List Direction → ℕ → ℕ → Block
  | [], _, _ => .skip
  | d::ds, x, a => .seq (applyOne n k p q x a d)
      (batch n k p q ds (x+d.read n k) (a+d.write n k))

theorem Stored.batch (h : Stored G ps p q x s) (qs : List (Request V)) (wide : 1 < 2^w)
    (data : OutputsSlice s.mem x (inputs ps.length qs))
    (src : x+inputSize N ps.length (schedule qs) ≤ a)
    (room : a+outputSize N ps.length (schedule qs)+N+N < 2^w) :
    ∃ t, ExecWithin w (Queries.batch N ps.length p q (schedule qs) x a) s t
        (queryTime N ps.length (schedule qs)) ∧
      OutputsSlice t.mem a (answers G ps qs) ∧ ∀ j, j < a → t.mem j = s.mem j := by
  induction qs generalizing s x a with
  | nil => exact ⟨s,⟨0,Nat.zero_le _,.skip⟩,by simp [answers,OutputsSlice],fun _ _ => rfl⟩
  | cons z qs ih =>
    change x+(z.direction.read N ps.length + inputSize N ps.length (schedule qs)) ≤ a at src
    change a+(z.direction.write N ps.length + outputSize N ps.length (schedule qs))+N+N < 2^w at room
    obtain ⟨first,more⟩ := MatrixAlgorithms.split (l := z.input ps.length)
      (r := inputs ps.length qs) data
    rw [Request.input_length] at more
    obtain ⟨u,go,out,low⟩ := h.apply (a := a) z wide first (by omega) (by omega)
    have next := h.keep (Nat.le_add_right x (z.direction.read N ps.length))
      (t := u) (fun j hj => low j (by omega))
    obtain ⟨t,run,tail,keep⟩ := ih (a := a+z.direction.write N ps.length) next
      (Record.keepSlice more fun j _ hi => low j (by rw [inputs_length] at hi; omega))
      (by omega) (by omega)
    refine ⟨_,go.seq run,?_,fun j hj => (keep j (by omega)).trans (low j hj)⟩
    change OutputsSlice _ _ (answer G ps z ++ answers G ps qs)
    apply joinSlices
    · exact Record.keepSlice out fun j _ hi => keep j (by rwa [answer_length] at hi)
    rwa [answer_length]

end GraphAlgorithms.Congestion.Network.Queries
