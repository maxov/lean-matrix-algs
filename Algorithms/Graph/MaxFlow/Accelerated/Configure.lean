import Computation.Parameters.Record
import Algorithms.Graph.MaxFlow.Accelerated.Header
import Algorithms.Graph.MaxFlow.Request

/-! Construct both register banks, the terminal indices and the output
length from the query and the parameters computed on the input graph.
Only the three occupied memory regions are written. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Accelerated
open MatrixAlgorithms MatrixAlgorithms.Workspace RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Balance LevelOrder
open Record (Source)
open RAMLib.Parameters (Template Word Context)
variable {w n m k b p q : ℕ} {x : Machine} {ε : ℝ}

private theorem emit_spec (f : Fin n → FieldSource) {xs : Cells}
    (eq : List.ofFn (fun i => Source.val x (f i)) = xs)
    (ok : Record.Valid w xs) (room : p+n < 2^w) :
    ∃ y, Exec w (Source.emit p f) x y (3*n) ∧ OutputsSlice y.mem p xs ∧
      Source.bank y = Source.bank x ∧ ∀ j, j < p → y.mem j = x.mem j := by
  subst xs
  obtain ⟨y,go,out,regs,keep⟩ := Source.emit_spec (s := x) f room (fun i =>
    ok _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  exact ⟨_,go,out,regs,fun j hj => keep j (.inl hj)⟩

def configure (n m k b p q : ℕ) : Workspace.Program :=
  .seq (settings n b) <|
  .seq (Source.emit p (header (pitch n k b) (outer n k b))) <|
  .seq (Source.emit (p+64) (last m))
    (Source.emit q (header (page n k b) (innerArgs n k b)))

def configCost (ε : ℝ) := 4*Setup.exponent ε+407

section
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Network V E} {ps : List (V → V)} {s t : V}
local notation "N" => Fintype.card V
local notation "A" => Fintype.card (Subtype (· ∈ live G.cap))
local notation "B" => G.autoBits
local notation "M" => Fintype.card E
local notation "Y" => Setup.inverse ε

variable (G) in
def controls (s t : V) (ε : ℝ) :=
  request G s t (dim N A B) (width B) B (calls B (Setup.inverse ε)) (ε/2) (1+ε)

theorem configure_spec (pos : 0 < ε) (len : ps.length = B+1)
    (input : [x.regs 85,x.regs 86,x.regs 87] = query s t ε)
    (fit : Expanded.limit (pitch N A B) A N M ≤ p)
    (apart : p+67 ≤ q) (room : q+64 < 2^w) :
    ∃ y, ExecWithin w (configure N M A B p q) x y (configCost ε) ∧
      OutputsSlice y.mem p (controls G s t ε) ∧ OutputsSlice y.mem q (child N A B Y) ∧
      ∀ j, j < p → y.mem j = x.mem j := by
  obtain ⟨size,cap,_⟩ := sizes (G := G.solverGraph) (Fintype.card_pos_iff.mpr ⟨s⟩) len
  obtain ⟨col,num⟩ := counts (E := ↥(live G.cap)) len
  rw [col,num] at cap
  unfold Expanded.limit Expanded.offset Expanded.start at fit
  have ok : 64+32*pitch N A B < 2^w := by omega
  have req := request_valid (u := s) (v := t) (T := width B) (L := B) («M» := calls B Y)
    (δ := ε/2) (c := 1+ε) len size ok (by omega)
  rw [request,List.append_assoc] at req
  have valid : Record.Valid w (child N A B Y) := by
    intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    have := cap.nested
    exact register_valid (by omega : 64+32*page N A B < 2^w) (cap.valid ok _) i
  let i : Workspace.Cell := .inl (Fintype.equivFin V s).val
  let j : Workspace.Cell := .inl (Fintype.equivFin V t).val
  change [x.regs 85,x.regs 86,x.regs 87] = [i,j,.inr ε] at input
  simp only [List.cons.injEq] at input
  obtain ⟨a,compute,h,mem⟩ := settings_spec N w G.solver_input.pos pos input.1 input.2.1 input.2.2.1
  obtain ⟨d,emit,outerBank,reg,keep⟩ := emit_spec _ (h.outer_eq A)
    (fun v hv => req v (List.mem_append_left _ hv)) (by omega : p+64 < 2^w)
  have hd := h.keep reg
  have suffix : Record.Valid w [i,j,.inl M] := fun v hv => req v (List.mem_append_right _ hv)
  obtain ⟨e,tail,pair,reg',keep'⟩ := emit_spec _ (hd.last_eq M) suffix (by omega : p+64+3 < 2^w)
  obtain ⟨z,write,bank,_,frame⟩ := emit_spec _ ((hd.keep reg').inner_eq A) valid room
  have data : OutputsSlice e.mem p (controls G s t ε) := by
    rw [controls,request,List.append_assoc]
    have hz := Record.keepSlice (other := e.mem) outerBank (fun r _ hr => keep' r (by
      rw [head,List.length_ofFn] at hr
      exact hr))
    apply joinSlices hz
    rw [head,List.length_ofFn]
    exact pair
  refine ⟨_,(compute.seq (emit.seq (tail.seq write))).within.mono (by unfold configCost; omega),
    Record.keepSlice data ?_,bank,fun r hr => (frame _ (by omega)).trans
      ((keep' _ (by omega)).trans ((keep _ hr).trans (congrFun mem _)))⟩
  intro r _ hr
  rw [controls,request_length] at hr
  exact frame r (by omega)

end

theorem configure_template {α : Type} {l : ℕ} {C : Context α l} {N M K B P Q : α → ℕ}
    (hn : Word C N) (hm : Word C M) (hk : Word C K) (hb : Word C B)
    (hp : Word C P) (hq : Word C Q) :
    Template C (fun d => configure (N d) (M d) (K d) (B d) (P d) (Q d)) := by
  have pitchW : Word C (fun d => pitch (N d) (K d) (B d)) := by
    simp only [pitch,stride,dim,page]; parameter_arith
  have pageW : Word C (fun d => page (N d) (K d) (B d)) := by
    simp only [page]; parameter_arith
  unfold configure
  refine .seq ?_ (.seq (Source.template hp (header_template pitchW (outer_template hn hk hb)))
    (.seq (Source.template (hp.add (.const 64)) ?_)
      (Source.template hq (header_template pageW (inner_template hn hk hb)))))
  · simp only [settings,precision,unitIters,columns,width]
    parameter_code <;> parameter_arith
  intro i
  by_cases h : i = 0
  · simp only [last,h,ite_true]; exact .fixed _
  by_cases h' : i = 1
  · simp only [last,h',ite_true]; exact .fixed _
  simp only [last,h,h',ite_false,Source.fetch]
  exact .word _ hm

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Accelerated
