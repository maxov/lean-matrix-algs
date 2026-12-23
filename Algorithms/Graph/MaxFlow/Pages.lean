import Algorithms.Graph.MaxFlow.Transfer
import Algorithms.Graph.FairFlow.RestoredProgram
import Algorithms.Graph.FairFlow.Header
import Algorithms.Graph.FairFlow.Theory.LevelDimensions
import Algorithms.Graph.FairFlow.OwnerSpace

/-! A request carries a dimension-dependent header, two terminals and the
original number of edges. All graph-dependent arrays come from the online
construction. Move the four slices to the solver pages and install the source. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Indexed
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open LevelOrder Balance
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Network V E} {u v : V} {ps : List (V → V)} {w r D T L M : ℕ} {δ c : ℝ} {s : Machine}
local notation "N" => Fintype.card V
local notation "A" => Fintype.card (Subtype (· ∈ live G.cap))
local notation "B" => G.autoBits

def head (n m k D T L M : ℕ) (δ c : ℝ) :=
  List.ofFn (registers (stride D) (solverHeader n m (k*n) k (k*n) D T L M δ c))

variable (G) in
def request (u v : V) (D T L M : ℕ) (δ c : ℝ) :=
  head N A (B+1) D T L M δ c ++ keys (terminals u v) ++ [Sum.inl (Fintype.card E)]

def ownerBase (r m : ℕ) := r+66+(3+m)+COO.height m

def ownerSize (n k : ℕ) := (k+1)*(n+1)

def endAt (r n m k : ℕ) := ownerBase r m + ownerSize n k

variable (G) in
structure Staged (u v : V) (ps : List (V → V))
    (r D T L M : ℕ) (δ c : ℝ) (s : Machine) : Prop where
  config : OutputsSlice s.mem r (head N A (B+1) D T L M δ c ++ keys (terminals u v))
  params : OutputsSlice s.mem (r+66) (Expanded.params G.liveIndex G.unitCap)
  graph : OutputsSlice s.mem (r+66+(3+A)) G.solverGraph.indexed.cells
  owners : OutputsSlice s.mem (ownerBase r A) (queryCells (layers ps))

theorem head_eq (len : ps.length = B+1) :
    head N A (B+1) D T L M δ c =
      List.ofFn (registers (stride D) (layoutArgs G.solverGraph (tests ps) (layers ps)
        D T L M u δ c)) := by
  rw [layout_header,LevelOrder.entries,Fintype.card_prod,Fintype.card_fin,len]
  rfl

omit [DecidableEq V] [DecidableEq E] in
theorem request_length : (request G u v D T L M δ c).length = 67 := by
  simp [request,head,keys]

omit [DecidableEq V] [Fintype V] in
theorem params_length : (Expanded.params G.liveIndex G.unitCap).length = 3+A := by
  rw [Expanded.params,List.length_cons,List.length_cons,index_length]
  omega

omit [DecidableEq V] [Fintype V] in
theorem params_valid (hk : A < 2^w) (hm : Fintype.card E < 2^w) :
    Record.Valid w (Expanded.params G.liveIndex G.unitCap) := by
  intro x hx
  simp only [Expanded.params,index_cells,List.mem_cons,List.mem_ofFn] at hx
  rcases hx with rfl|rfl|rfl|⟨i,rfl⟩
  · exact decide_eq_true hm
  · rfl
  · exact decide_eq_true hk
  exact decide_eq_true ((G.liveIndex i).isLt.trans hm)

theorem request_valid (len : ps.length = B+1)
    (dim : G.solverGraph.Dimensions (tests ps) D) (room : 64+32*stride D < 2^w)
    (hm : Fintype.card E < 2^w) :
    Record.Valid w (request G u v D T L M δ c) := by
  have size := dim.owner_space u (layers ps) (Fintype.card_prod ..)
  have ok := layoutArgs_valid dim room size T L M δ c
  rw [request,head_eq (u := u) len]
  intro x hx
  simp only [List.mem_append,List.mem_ofFn,List.mem_singleton] at hx
  rcases hx with (⟨i,rfl⟩|h)|rfl
  · exact register_valid room ok _
  · have := dim.vertices
    unfold stride at room
    exact keys_valid _ (by omega) x h
  exact decide_eq_true hm

def loadPages (r n m k a : ℕ) : Workspace.Program :=
  .seq (transfer r 0 66) <|
  .seq (transfer (r+66) (Expanded.start a) (3+m)) <|
  .seq (transfer (r+66+(3+m)) (base a 2) (COO.height m))
    (transfer (ownerBase r m) (base a 1) (ownerSize n k))

def pageTime (n m k : ℕ) :=
  (7*66+7)+((7*(3+m)+7)+((7*COO.height m+7)+(7*ownerSize n k+7)))

variable (G) in
structure Pages (u v : V) (ps : List (V → V))
    (D T L M : ℕ) (δ c : ℝ) (s : Machine) : Prop where
  config : OutputsSlice s.mem 0 (head N A (B+1) D T L M δ c ++ keys (terminals u v))
  params : OutputsSlice s.mem (Expanded.start (stride D)) (Expanded.params G.liveIndex G.unitCap)
  graph : Packed (stride D) s 2 G.solverGraph.indexed.cells
  owners : Packed (stride D) s 1 (queryCells (layers ps))

theorem loadPages_spec (len : ps.length = B+1) (dim : G.solverGraph.Dimensions (tests ps) D)
    (data : Staged G u v ps r D T L M δ c s)
    (sep : Expanded.limit (stride D) A N (Fintype.card E) ≤ r)
    (room : endAt r N A (B+1) < 2^w) :
    ∃ t, ExecWithin w (loadPages r N A (B+1) (stride D)) s t (pageTime N A (B+1)) ∧
      Pages G u v ps D T L M δ c t ∧
      ∀ j, r ≤ j → t.mem j = s.mem j := by
  have graph : G.solverGraph.indexed.cells.length = COO.height A := by
    rw [Graph.cells,COO.triples_length]
  have gl := graphFits dim
  have size := dim.owner_space u (layers ps) (Fintype.card_prod ..)
  have owners : (queryCells (layers ps)).length = ownerSize N (B+1) := by
    rw [query_length,Fintype.card_fin,len]; rfl
  have ol : ownerSize N (B+1) < stride D := by
    rw [owner_length,Fintype.card_fin,len] at size
    exact size
  have pitch : 4 ≤ stride D := by unfold stride; omega
  have lo : base (stride D) 1 = 64+stride D := by simp [base]
  have hi : base (stride D) 2 = 64+2*stride D := rfl
  have top : Expanded.start (stride D) = 64+32*stride D := rfl
  unfold Expanded.limit Expanded.offset at sep
  unfold endAt ownerBase at room
  have fit : 64+32*stride D < 2^w := by omega
  have one : 1 < 2^w := by omega
  have req := request_valid (u := u) (v := v) (δ := δ) (c := c) (T := T) (L := L) (M := M)
    len dim fit (by omega)
  have fixed : (head N A (B+1) D T L M δ c ++ keys (terminals u v)).length = 66 := by
    simp [head,keys]
  obtain ⟨z,init,config,rest⟩ := transfer_spec (p := 0) one (by omega) (by omega) (.inr (by omega))
    data.config fixed (fun x hx => req x (List.mem_append_left _ hx))
  obtain ⟨d,save,extra,keep⟩ := transfer_spec (s := z) (p := Expanded.start (stride D)) one
    (by omega) (by omega) (.inr (by omega))
    (Record.keepSlice data.params fun j hj _ => rest _ (by omega))
    params_length (params_valid (by omega) (by omega))
  obtain ⟨e,move,edges,fr⟩ := transfer_spec (s := d) (p := base (stride D) 2) one
    (by omega) (by omega) (.inr (by omega))
    (Record.keepSlice data.graph fun j hj _ => (keep _ (by omega)).trans (rest _ (by omega)))
    graph (triples_valid _ (by omega) (by omega) (by omega))
  have labels : Record.Valid w (queryCells (layers ps)) := by
    apply Boundary.labels_valid
    rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,len]
    unfold ownerSize at ol
    rw [Nat.succ_mul,Nat.mul_succ] at ol
    omega
  obtain ⟨t,last,out,frame⟩ := transfer_spec (s := e) (p := base (stride D) 1) one
    (by omega) (by unfold ownerBase; omega) (.inr (by unfold ownerBase; omega))
    (Record.keepSlice data.owners fun j hj _ => by
      unfold ownerBase at hj
      exact (fr _ (by omega)).trans ((keep _ (by omega)).trans (rest _ (by omega))))
    owners labels
  refine ⟨_,init.seq (save.seq (move.seq last)),⟨Record.keepSlice config ?_,
    Record.keepSlice extra ?_,⟨gl,Record.keepSlice edges ?_⟩,⟨by omega,out⟩⟩,?_⟩
  · intro j _ hj
    exact (frame _ (by omega)).trans ((fr _ (by omega)).trans (keep _ (by omega)))
  · intro j hj _
    exact (frame _ (by omega)).trans (fr _ (by omega))
  · intro j hj _
    exact frame _ (by omega)
  intro j hj
  exact (frame _ (by omega)).trans ((fr _ (by omega)).trans
    ((keep _ (by omega)).trans (rest _ (by omega))))

end GraphAlgorithms.Congestion.Network.MaxFlow
