import Algorithms.Graph.Congestion.Theory.Operator
import Algorithms.Graph.Queries.Forward

/-! Multiply by the transpose in level order, accumulating in one output
vector with two reusable temporary vectors. No transpose is materialized. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Queries
open MatrixAlgorithms Kernel Indexed RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (G : Network V E) {w p q r a x n k : ℕ} {s t : D}
local notation "N" => Fintype.card V
local notation "M" => Fintype.card E
local notation "enumV" => Fintype.equivFin V

def rows : ℕ → (ℕ → V → ℝ) → Cells
  | 0, _ => []
  | k+1, y => column (y 0) ++ rows k (fun i => y (i+1))

omit [DecidableEq V] in
@[simp] theorem rows_length (y : ℕ → V → ℝ) : (rows k y).length = k*N := by
  induction k generalizing y with
  | zero => simp [rows]
  | succ k ih => rw [rows,List.length_append,column_length,ih,Nat.succ_mul,add_comm]

def dual (ps : List (V → V)) (y : ℕ → V → ℝ) :=
  COO.gatherGroups ps.get (G.factor ps) fun iv => y iv.1.val iv.2

theorem dual_cons (P : V → V) (ps : List (V → V)) (y : ℕ → V → ℝ) :
    COO.flatten (dual G (P::ps) y) =
      fun i => (weights G P (labels enumV P i) * COO.flatten (y 0) (labels enumV P i)) +
        COO.flatten (dual G ps (fun j => y (j+1))) i := by
  funext i
  simp only [dual,COO.flatten,COO.gatherGroups,List.length_cons]
  rw [Fin.sum_univ_succ]
  simp [weights,scaleOf,labels,COO.flatten,multiplier,factor,capacity]

def pullArgs (n q a : ℕ) : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.const 2 (.word n))) <|
  .seq (.op (.const 4 (.word (a+n+n)))) <| .seq (.op (.const 5 (.word (a+n))))
    (.op (.const 7 (.word q)))

def pull (n q a : ℕ) : Block :=
  .seq (pullArgs n q a) <| .seq Kernel.gather (zipAt n (a+n+n) a a Scalar.add.code)

theorem pull_spec {i : Fin n → Fin n} {v z : Vec n} (wide : 1 < 2^w) (low : q+n ≤ a)
    (room : a+n+n+n < 2^w) (ids : Indices s q i) (data : Holds s (a+n) v) (acc : Holds s a z) :
    ∃ t, ExecWithin w (pull n q a) s t (19*n+16) ∧
      Holds t a (fun j => v (i j) + z j) ∧ ∀ j, j < a → t.mem j = s.mem j := by
  have args : ∃ u, Exec w (pullArgs n q a) s u 5 ∧ Bounds u n ∧
      u.regs 4 = .inl (a+n+n) ∧ u.regs 5 = .inl (a+n) ∧ u.regs 7 = .inl q ∧ u.mem = s.mem :=
    ⟨_,thenDo 4 (exec_word wide) <| thenDo 3 (exec_word (by omega : n < 2^w)) <|
      thenDo 2 (exec_word (by omega : a+n+n < 2^w)) <| thenDo 1 (exec_word (by omega : a+n < 2^w))
        (exec_word (by omega : q < 2^w)),⟨rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
  obtain ⟨u,set,h,dst,ptr,key,mem⟩ := args
  obtain ⟨d,get,_,col,_,fr⟩ := gather_spec (w := w) (index := i) (x := v) h dst ptr key
    (by omega) room.le (by omega) (by omega) (.inl le_rfl) (.inl (by omega))
    (fun j => (congrFun mem _).trans (data j)) (fun j => (congrFun mem _).trans (ids j))
  have kept : Holds d a z := fun j => (fr _ (by omega)).trans ((congrFun mem _).trans (acc j))
  obtain ⟨t,add,out,rest⟩ := zipAt_spec (r := a) Scalar.add.correct col kept wide room
    (by omega) (by omega) (.inr (by omega)) (.inr le_rfl)
  refine ⟨_,(set.seq (get.seq add)).within.mono ?_,out,fun j hj =>
    (rest j (.inl hj)).trans ((fr _ (by omega)).trans (congrFun mem j))⟩
  change 5 + (1 + (n*9+2) + ((9+1)*n+8)) ≤ _
  omega

def backward (n a : ℕ) : ℕ → ℕ → ℕ → ℕ → Block
  | 0, _, _, _ => fillAt n a 0
  | k+1, p, q, x => .seq (backward n a k (p+n) (q+n) (x+n)) <|
      .seq (zipAt n p x (a+n) Scalar.mul.code) (pull n q a)

theorem backward_spec (ps : List (V → V)) (y : ℕ → V → ℝ) (wide : 1 < 2^w)
    (h : Stored G ps p q x s) (data : OutputsSlice s.mem x (rows ps.length y))
    (src : x+ps.length*N ≤ a) (room : a+N+N+N < 2^w) :
    ∃ t, ExecWithin w (backward N a ps.length p q x) s t
        (4*N+8+ps.length*(29*N+24)) ∧
      Holds t a (COO.flatten (dual G ps y)) ∧ ∀ j, j < a → t.mem j = s.mem j := by
  induction ps generalizing p q x y with
  | nil =>
    obtain ⟨t,go,out,fr⟩ := fillAt_spec s wide (by omega : a+N < 2^w) 0
    refine ⟨_,go.within.mono ?_,?_,fun j hj => fr j (.inl hj)⟩
    · simp
    intro i
    simpa [dual,COO.flatten,COO.gatherGroups] using out i
  | cons P ps ih =>
    obtain ⟨f,ids,tail⟩ := h.uncons
    have l := tail.left
    have r := tail.right
    rw [List.length_cons,Nat.succ_mul] at src
    rw [List.length_cons,rows] at data
    obtain ⟨top,rest⟩ := MatrixAlgorithms.split data
    rw [column_length] at rest
    obtain ⟨u,run,acc,low⟩ := ih (x := x+N) (fun j => y (j+1))
      (tail.keep (by omega) (fun _ _ => rfl)) rest (by omega)
    have wu : Holds u p (weights G P) := fun i => (low _ (by omega)).trans (f i)
    have yu : Holds u x (COO.flatten (y 0)) := fun i =>
      (low _ (by omega)).trans (readFields top i)
    obtain ⟨v,scale,out,mem⟩ := zipAt_spec (r := a+N) multiply wu yu wide (by omega) (by omega)
      (by omega) (.inl (by omega)) (.inl (by omega))
    obtain ⟨t,go,total,fr⟩ := pull_spec (i := labels enumV P) (z := COO.flatten (dual G ps
      (fun j => y (j+1)))) (q := q) wide (by omega) room
      (fun i => (mem _ (by omega)).trans ((low _ (by omega)).trans (ids i))) out
      (fun i => (mem _ (by omega)).trans (acc i))
    rw [List.length_cons,backward,Nat.succ_mul ps.length,dual_cons]
    refine ⟨_,(run.seq (scale.within.seq go)).mono ?_,total,
      fun j hj => (fr j hj).trans ((mem j (by omega)).trans (low j hj))⟩
    omega

end GraphAlgorithms.Congestion.Network.Queries
