import Algorithms.Graph.MaxFlow.Accelerated.Settings
import Computation.Parameters.Tactic

/-! Fixed layouts for both solvers. The reference literals below depend
only on dimensions. Prove that the parameter compiler can construct each
one from the four integers measured by the graph pass. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Accelerated
open MatrixAlgorithms MatrixAlgorithms.Workspace RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Balance
open Record (Source)
open RAMLib.Parameters (Template Word Context)
variable {n k b : ℕ} {ε : ℝ} {x : Machine} {u v : Workspace.Cell}
abbrev FieldSource := Source 86

def header (a : ℕ) (args : ℕ → FieldSource) (i : Workspace.Slot) : FieldSource :=
  if i.val < 32 then .word (64+i.val*a) else if i.val = 32 then .word 0
  else if i.val = 33 then .word 1 else args i.val

private theorem values {a : ℕ} {args : ℕ → FieldSource} {xs : ℕ → Workspace.Cell}
    (h : ∀ i, 34 ≤ i → i < 64 → Source.val x (args i) = xs i) :
    List.ofFn (fun i => Source.val x (header a args i)) = List.ofFn (registers a xs) := by
  congr 1
  funext i
  unfold header registers
  split <;> first | rfl | split <;> first | rfl | split <;> first | rfl | exact h i (by omega) i.isLt

def outer (n k b : ℕ) : ℕ → FieldSource
  | 34 => .word n
  | 35 => .word k
  | 36 => .word (columns n b)
  | 37 => .rational 0
  | 38 => .rational 1
  | 39 => .rational (1/(4*(width b : ℚ)))
  | 40 => .rational (roundCount (columns n b) (width b))
  | 41 => .rational (1/2)
  | 42 => .rational 2
  | 43 => .rational (-1)
  | 44 => .reg 4
  | 45 => .word (base (pitch n k b) 14+14*k)
  | 46 => .word (base (pitch n k b) 10+n)
  | 47 => .word (base (pitch n k b) 6+k*3)
  | 48 => .word (base (pitch n k b) 1+((b+1)+1)*(n+1))
  | 49 => .rational (-2)
  | 50 => .word (n+1)
  | 51 => .reg 85
  | 53 => .rational (1/4)
  | 54 => .rational (3/4)
  | 55 => .word (2*((b+1)*n))
  | 56 => .word (base (pitch n k b) 2+1)
  | 57 => .word (base (pitch n k b) 3+COO.weights (2*((b+1)*n)))
  | 58 => .word (base (pitch n k b) 2+COO.columns k)
  | 59 => .word (base (pitch n k b) 2+COO.weights k)
  | 60 => .rational 1
  | 61 => .rational b
  | 62 => .reg 5
  | 63 => .word ((b+1)*n+1)
  | _ => .word 0

def innerArgs (n k b : ℕ) : ℕ → FieldSource
  | 34 => .word k
  | 35 => .word (columns n b)
  | 36 => .reg 6
  | 37 => .reg 7
  | 38 => .rational 1
  | 39 => .rational 0
  | 40 => .word (base (pitch n k b) 6)
  | 41 => .word (base (pitch n k b) 7)
  | 42 => .word (COO.height (entries k b))
  | 43 => .word (base (pitch n k b) 21)
  | 44 => .word (entries k b)
  | _ => .word 0

def last (m : ℕ) (i : Fin 3) : FieldSource :=
  if i = 0 then .reg 83 else if i = 1 then .reg 84 else .word m

def child (n k b Y : ℕ) :=
  Search.child (pitch n k b) (page n k b) k (columns n b) (entries k b) (width b) b Y

theorem Values.outer_eq (h : Values n b ε u v x) (k : ℕ) :
    List.ofFn (fun i => Source.val x (header (pitch n k b) (outer n k b) i)) =
    head n k (b+1) (dim n k b) (width b) b (calls b (Setup.inverse ε)) (ε/2) (1+ε) := by
  apply values
  intro i lo hi
  interval_cases i <;> first
    | rfl
    | exact h.factor
    | exact h.count
    | simp [outer,Source.val,solverHeader,tableHeader,fairHeader,passHeader,repairHeader,
        Balance.rate,h.tolerance]
  ring

theorem Values.inner_eq (h : Values n b ε u v x) (k : ℕ) :
    List.ofFn (fun i => Source.val x (header (page n k b) (innerArgs n k b) i)) =
    child n k b (Setup.inverse ε) := by
  apply values
  intro i lo hi
  interval_cases i <;> first | rfl | exact h.accuracy | exact h.length

theorem Values.last_eq (h : Values n b ε u v x) (m : ℕ) :
    List.ofFn (fun i => Source.val x (last m i)) = [u,v,.inl m] := by
  rw [← h.left,← h.right]
  rfl

variable {α : Type} {p : ℕ} {C : Context α p} {N K B A : α → ℕ}

theorem header_template {args : α → ℕ → FieldSource} (size : Word C A)
    (ok : ∀ i, 34 ≤ i → i < 64 → Template C (fun d => (args d i).fetch))
    (i : Workspace.Slot) : Template C (fun d => (header (A d) (args d) i).fetch) := by
  unfold header
  by_cases small : i.val < 32
  · simp only [small,ite_true,Source.fetch]
    parameter_code
    parameter_arith
  by_cases low : i.val = 32
  · simp only [low,ite_true]; exact .fixed _
  by_cases hi : i.val = 33
  · simp only [hi,ite_true]; exact .fixed _
  simpa only [small,low,hi,ite_false] using ok i.val (by omega) i.isLt

set_option maxHeartbeats 1500000 in
theorem outer_template (hn : Word C N) (hk : Word C K) (hb : Word C B) :
    ∀ i, 34 ≤ i → i < 64 → Template C (fun d => (outer (N d) (K d) (B d) i).fetch) := by
  intro i lo hi
  interval_cases i <;> simp only [outer,Source.fetch,base,pitch,stride,dim,page,columns,width,
    COO.weights,COO.columns,roundCount,RAMLib.Weights.rounds,Order.orderDepth] <;>
    parameter_code <;> parameter_arith

theorem inner_template (hn : Word C N) (hk : Word C K) (hb : Word C B) :
    ∀ i, 34 ≤ i → i < 64 → Template C (fun d => (innerArgs (N d) (K d) (B d) i).fetch) := by
  intro i lo hi
  interval_cases i <;> simp only [innerArgs,Source.fetch,base,pitch,stride,dim,page,columns,
    entries,COO.height,COO.weights,COO.columns] <;> parameter_code <;> parameter_arith

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Accelerated
