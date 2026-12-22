import Algorithms.Graph.FairFlow.LevelSegment
import Algorithms.Machine.Record.Template

/-! A common header for solvers with complete level tables.
Only the dimensions, page stride and bit length depend on the call. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.LevelOrder
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Balance
variable {n m k w r p : ℕ} {s : Data real r}

inductive Parameter where
  | vertices | edges | levelCount | memberships | pageSize | bits

def parameters (n m k : ℕ) : Parameter → ℕ
  | .vertices => n
  | .edges => m
  | .levelCount => k
  | .memberships => k*n
  | .pageSize => pitch n m k
  | .bits => orderDepth (k*n*2)

def argument (T L M : ℕ) (δ c : ℚ) : ℕ → Record.Entry Parameter
  | 33 => .word 1 []
  | 34 => .word 0 [.vertices]
  | 35 => .word 0 [.edges]
  | 36 | 55 => .word 0 [.memberships,.memberships]
  | 37 => .literal 0
  | 38 | 60 => .literal 1
  | 39 => .literal (1/(4*T))
  | 40 => .scale (8*T^2) .bits
  | 41 => .literal (1/2)
  | 42 => .literal 2
  | 43 => .literal (-1)
  | 44 => .literal c
  | 45 => .word 64 (List.replicate 14 Parameter.pageSize ++ List.replicate 14 Parameter.edges)
  | 46 => .word 64 (List.replicate 10 Parameter.pageSize ++ [.vertices])
  | 47 => .word 64 (List.replicate 6 Parameter.pageSize ++ [.edges,.edges,.edges])
  | 48 => .word 65 [.pageSize,.memberships,.levelCount,.vertices]
  | 49 => .literal (-2)
  | 50 => .word 1 [.vertices]
  | 51 => .literal (2*δ)
  | 53 => .literal (1/4)
  | 54 => .literal (3/4)
  | 56 => .word 65 [.pageSize,.pageSize]
  | 57 => .word 67 [.pageSize,.pageSize,.pageSize,.memberships,.memberships,.memberships,.memberships]
  | 58 => .word 66 [.pageSize,.pageSize,.edges]
  | 59 => .word 67 [.pageSize,.pageSize,.edges,.edges]
  | 61 => .literal L
  | 62 => .literal M
  | 63 => .word 1 [.memberships]
  | _ => .word 0 []

def template (T L M : ℕ) (δ c : ℚ) :=
  List.ofFn fun j : Slot => if j.val < 32 then Record.Entry.word 64 (List.replicate j.val Parameter.pageSize)
    else argument T L M δ c j.val

theorem price (T L M : ℕ) (δ c : ℚ) :
    ∀ e ∈ template T L M δ c, e.cost+2 ≤ 34 := by
  intro e he
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
  split
  · simp [Record.Entry.cost]; omega
  unfold argument
  split <;> simp [Record.Entry.cost]

theorem template_eq (n m k T L M : ℕ) (δ c : ℚ) :
    (template T L M δ c).map (Record.Entry.value ℝ (parameters n m k)) =
      header n m k T L M δ c := by
  rw [template,List.map_ofFn,header]
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply,registers]
  split
  · simp [Record.Entry.value,parameters,List.sum_replicate]
  suffices aux : ∀ i : ℕ, 32 ≤ i → i < 64 →
      (argument T L M δ c i).value ℝ (parameters n m k) =
      (if i = 32 then .inl 0 else if i = 33 then .inl 1 else
        solverHeader n m (k*n) k (k*n) (records n m k) T L M δ c i) from
    aux j.val (by omega) j.isLt
  intro i lo hi
  interval_cases i
  all_goals
    simp only [argument,Record.Entry.value,List.map_append,List.sum_append,List.map_replicate,
      List.sum_replicate,smul_eq_mul,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      parameters,solverHeader,tableHeader,fairHeader,repairHeader,passHeader,Balance.rate,roundCount,
      Weights.rounds,pitch,base,COO.weights,COO.columns]
  all_goals norm_num
  all_goals ring

end GraphAlgorithms.Congestion.Network.LevelOrder
