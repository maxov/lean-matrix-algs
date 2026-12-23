import Algorithms.Graph.MaxFlow.Configure

/-!
# Raw maximum-flow input

The fields following the original graph are the two terminal indices
and one real accuracy. Construct the internal request in fresh memory.
-/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Balance LevelOrder
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Network V E} {w m p q : ℕ} {u v : V} {ε : ℝ} {s : Machine}
local notation "N" => Fintype.card V
local notation "A" => Fintype.card (Subtype (· ∈ live G.cap))
local notation "B" => G.autoBits
local notation "M" => Fintype.card E
local notation "D₀" => LevelOrder.records N A (B+1)

def query (u v : V) (ε : ℝ) := keys (terminals u v) ++ [.inr ε]

omit [DecidableEq V] in
theorem query_length : (query u v ε).length = 3 := by simp [query,keys]

omit [DecidableEq V] in
theorem query_valid (fit : N < 2^w) : Record.Valid w (query u v ε) :=
  (keys_valid _ fit).append (fun x hx => by rw [List.mem_singleton.mp hx]; rfl)

variable (G) in
def encoded (u v : V) (ε : ℝ) := G.rawCells ++ query u v ε

variable (G) in
def controls (u v : V) (ε : ℝ) :=
  let Y := Setup.inverse ε
  request G u v D₀ (lengthScale B Y) B (stages B Y) (1/(precision B Y:ℝ)) (1+ε)

namespace Setup

def count (p m : ℕ) : Workspace.Program :=
  .seq (.op (.const 1 (.word m))) (.seq (.op (.const 0 (.word p))) (.op (.store 0 1)))

private theorem count_spec (s : Machine) (fit : m < 2^w) (top : p < 2^w) :
    ∃ t, Exec w (count p m) s t 3 ∧ OutputsSlice t.mem p [.inl m] ∧
      ∀ j, j < p → t.mem j = s.mem j := by
  let d := (s.set 1 (.inl m)).set 0 (.inl p)
  have store := Exec.store (k := w) (x := d) (addr := 0) (src := 1) (a := p)
    (by simp [d,Data.set,real,model,address,top]) (decide_eq_true fit)
  refine ⟨_,(exec_word fit).seq ((exec_word top).seq store),?_,
    fun j hj => Function.update_of_ne hj.ne _ _⟩
  rw [outputsSlice_cons]
  exact ⟨Function.update_self ..,fun i hi => by simp at hi⟩

def prepareAt (n m k b p q : ℕ) : Workspace.Program :=
  .seq (configure n k b p (q+2)) (.seq (transfer q (p+64) 2) (count (p+66) m))

theorem prepareAt_spec (ep : 0 < ε) (args : OutputsSlice s.mem q (query u v ε))
    (before : COO.width M ≤ q) (sep : q+3 ≤ p) (lo : 24 ≤ p)
    (room : p+Segment.space (pitch N A (B+1)) ≤ 2^w) :
    ∃ t, ExecWithin w (prepareAt N M A B p q) s t (configTime N B ε+24) ∧
      OutputsSlice t.mem p (controls G u v ε) ∧ (∀ j, j < p → t.mem j = s.mem j) ∧
      Record.Valid w (query u v ε) := by
  have bound := Segment.fit (pitch N A (B+1))
  have width : 64+32*pitch N A (B+1) < 2^w := by unfold Segment.space at room; omega
  have np : 0 < N := Fintype.card_pos_iff.mpr ⟨u⟩
  have bp := G.normalized_input.pos
  have fit : N < 2^w := by
    have : N ≤ (B+1)*N := Nat.le_mul_of_pos_left _ (by omega)
    unfold pitch stride LevelOrder.records at width
    omega
  have valid := keys_valid (terminals u v) fit
  let ps := List.replicate (B+1) (@id V)
  have len : ps.length = B+1 := List.length_replicate
  have ok := header_valid G.solverGraph ps u (by rw [len]; omega) (w := w)
    (by rw [len]; exact width) 1 B 1 (↑(0:ℚ)) (↑(0:ℚ))
  rw [len] at ok
  obtain ⟨pair,eps⟩ := splitCells args
  rw [keys,List.length_ofFn,outputsSlice_cons] at eps
  obtain ⟨a,go,data,mem⟩ := configure_spec np bp lo room ok (by omega) eps.1 ep
  unfold Segment.space at room
  have ml : M < 2^w := by unfold COO.width COO.height COO.weights COO.columns at before; omega
  have kl : (keys (terminals u v)).length = 2 := List.length_ofFn
  obtain ⟨d,move,pair',md⟩ := transfer_spec (s := a) (p := p+64)
    (by omega : 1 < 2^w) (by omega) (by omega) (.inl (by omega))
    (Record.keepSlice pair fun j _ hj => mem j (by omega)) kl valid
  obtain ⟨t,finish,last,mt⟩ := count_spec d ml (by omega : p+66 < 2^w)
  refine ⟨_,go.seq (move.seq finish.within),?_,?_,query_valid fit⟩
  · apply joinSlices
    · apply joinSlices
      · apply Record.keepSlice data
        intro j _ hj
        rw [header,List.length_ofFn] at hj
        exact (mt _ (by omega)).trans (md _ (.inl (by omega)))
      rw [head,List.length_ofFn]
      exact Record.keepSlice pair' (fun j _ hj => mt j (by omega))
    rw [List.length_append,head,List.length_ofFn,kl]
    exact last
  intro j hj
  exact (mt j (by omega)).trans ((md j (.inl (by omega))).trans (mem j hj))

def prepare (n m k b p : ℕ) := prepareAt n m k b p (COO.width m)

theorem prepare_spec (ep : 0 < ε)
    (input : OutputsSlice s.mem 0 (encoded G u v ε))
    (sep : COO.width M+3 ≤ p) (lo : 24 ≤ p)
    (room : p+Segment.space (pitch N A (B+1)) ≤ 2^w) :
    ∃ t, ExecWithin w (prepare N M A B p) s t (configTime N B ε+24) ∧
      OutputsSlice t.mem 0 G.rawCells ∧ OutputsSlice t.mem p (controls G u v ε) ∧
      Record.Valid w (query u v ε) := by
  obtain ⟨graph,args⟩ := splitCells input
  rw [zero_add,rawCells_length] at args
  obtain ⟨t,go,out,keep,valid⟩ := prepareAt_spec ep args le_rfl sep lo room
  refine ⟨_,go,Record.keepSlice graph ?_,out,valid⟩
  intro j _ hj
  rw [G.rawCells_length] at hj
  exact keep _ (by omega)

end Setup
end GraphAlgorithms.Congestion.Network.MaxFlow
