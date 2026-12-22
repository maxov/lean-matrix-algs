import Algorithms.Graph.Congestion.FinishLevel

/-! Combine initialization, the stack loop and row installation.
The array consumed by suffix refinement grows by one row. Both the
initial and final register contracts refer only to dimensions. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [FairRoutine V E]
    {G : Network V E} {b k w q H endAt : ℕ} {s : D} {body : Block}

def layout (n b q i : ℕ) : Layout n := ⟨q+i*n+n,depth b⟩

def levelCost (b n m H : ℕ) :=
  (H+34)*((3*depth b+1)*(n+2*m)+1)+n*31+35

def level (body : Block) : Block :=
  .seq initializeLevel (.seq (controller body) finishLevel)

theorem level_spec (r : Record V) (tape : Fin (depth b) → Draw V b k)
    (h : Prepares G r.1 (layout (Fintype.card V) b q r.1.length) (Fintype.equivFin V)
      (root tape) w H endAt s body)
    (limit : (layout (Fintype.card V) b q r.1.length).limit ≤ endAt) (room : endAt < 2^w)
    (head : Header (layout (Fintype.card V) b q r.1.length) s)
    (prev : OutputsSlice s.mem q (r.1.flatMap (Refinement.row (Fintype.equivFin V)))) :
    let z := G.advance b k r tape
    ∃ t, ExecWithin w (level body) s t (levelCost b (Fintype.card V) (Fintype.card E) H) ∧
      Header (layout (Fintype.card V) b q z.1.length) t ∧
      OutputsSlice t.mem q (z.1.flatMap (Refinement.row (Fintype.equivFin V))) ∧
      ∀ j, j < q+r.1.length*Fintype.card V ∨ endAt ≤ j → t.mem j = s.mem j := by
  let n := Fintype.card V
  let l := layout n b q r.1.length
  have fit : l.Fits w := limit.trans_lt room
  obtain ⟨u,start,init,fr⟩ := head.start fit tape rfl
  obtain ⟨v,walk,done,keep⟩ := controller_spec h fit limit init
    (fun j hj => fr j (hj.imp_right (limit.trans ·)))
  have before : OutputsSlice v.mem q (r.1.flatMap (Refinement.row (Fintype.equivFin V))) := by
    apply Algebraic.Record.keepSlice prev
    intro j _ hi
    rw [Algebraic.Record.cells_length _ (Refinement.row_length _)] at hi
    exact keep j (.inl (hi.trans_le (Nat.le_add_right ..)))
  obtain ⟨t,finish,header,result,rest⟩ := finishLevel_spec G r tape fit rfl done before
  have size : G.regionSize (root tape).vertices = n+2*Fintype.card E := G.records_total
  rw [size,show (root tape).remaining = depth b from rfl] at walk
  have eq : layout n b q (G.advance b k r tape).1.length = l.next := by
    simp [layout,l,Layout.next,advance,Nat.succ_mul,Nat.add_assoc]
  refine ⟨t,(start.seq (walk.seq finish)).mono (by unfold levelCost n at *; omega),
    eq.symm ▸ header,result,?_⟩
  intro j hj
  exact (rest j (hj.imp_right (limit.trans ·))).trans (keep j (hj.imp_left
    (fun lt => lt.trans_le (Nat.le_add_right ..))))

end GraphAlgorithms.Congestion.Network.Traversal
