import Algorithms.Graph.MaxFlow.Run
import Algorithms.Graph.Incidence.Dimensions

/-!
# Read graph parameters for a fixed maximum-flow program

The graph pass measures the scale and counts retained edges. Save the
two terminal indices and tolerance in registers before that pass reuses
their memory. The four integer parameters follow the solver registers.
-/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.Fixed
open MatrixAlgorithms MatrixAlgorithms.Workspace RAMLib RAMLib.Algebraic RAMLib.Registers
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Network V E} {w n m k b p : ℕ} {u v : V} {ε : ℝ} {s : Data real 92}
local notation "N" => Fintype.card V
local notation "A" => Fintype.card (Subtype (· ∈ live G.cap))
local notation "B" => G.autoBits
local notation "M" => Fintype.card E

def cursor : Code real 92 :=
  .seq (.op (.const 83 (.word 3))) <| .seq (.op (.const 84 (.word 1))) <|
  .seq (.op (.alu .wordAdd 82 ![88,84])) <| .seq (.op (.alu .wordMul 82 ![83,82]))
    (.op (.alu .wordAdd 82 ![82,84]))

private theorem cursor_spec (edges : s.regs 88 = .inl m) (room : COO.width m+3 < 2^w) :
    ∃ t, Exec w cursor s t 5 ∧ t.regs 82 = .inl (COO.width m) ∧ t.regs 84 = .inl 1 ∧
      t.regs 88 = s.regs 88 ∧ t.regs 89 = s.regs 89 ∧ t.mem = s.mem := by
  have eq : COO.width m = 3*(m+1)+1 := by unfold COO.width COO.height COO.weights COO.columns; omega
  rw [eq] at room ⊢
  unfold cursor
  exact ⟨_,thenDo 4 (exec_word (by omega : 3 < 2^w)) <|
    thenDo 3 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 2 (exec_wordAdd (u := m) (v := 1) (by exact edges) rfl (by omega)) <|
    thenDo 1 (exec_wordMul (i := 3) (j := m+1) rfl rfl (by omega) (by omega) (by omega)) <|
    exec_wordAdd (u := 3*(m+1)) (v := 1) rfl rfl (by omega),rfl,rfl,rfl,rfl,rfl⟩

def read : Code real 92 :=
  .seq (Edges.dimensions 88 89 90) <| .seq cursor <|
  .seq (Record.read 82 84 [85,86,87]) (.op (.const 0 (.word 0)))

def queryRegs (u v : V) (ε : ℝ) (s : Data real 92) :=
  [s.regs 85,s.regs 86,s.regs 87] = query u v ε

omit [DecidableEq V] [DecidableEq E] in
theorem read_spec (input : OutputsSlice s.mem 0 (encoded G u v ε))
    (room : COO.width M+N+3 < 2^w) :
    ∃ t, Exec w read s t 19 ∧ t.regs 0 = .inl 0 ∧
      t.regs 88 = .inl M ∧ t.regs 89 = .inl N ∧ queryRegs u v ε t ∧
      t.mem = s.mem ∧ Record.Valid w (query u v ε) := by
  obtain ⟨graph,args⟩ := splitCells input
  rw [zero_add,rawCells_length] at args
  obtain ⟨a,dim,edges,vertices,frame⟩ :=
    Edges.dimensions_spec ⟨_,_,G.indexed⟩ (m := 88) (n := 89) (tmp := 90) (s := s)
      (by decide) (by decide) (by decide) graph (by change COO.width M+N < 2^w; omega)
  obtain ⟨d,go,addr,one,me,ve,mem⟩ := cursor_spec edges (by omega : COO.width M+3 < 2^w)
  have valid := query_valid (u := u) (v := v) (ε := ε) (by omega : N < 2^w)
  have data : Record.Packed d (COO.width M) (query u v ε) := by
    rw [← frame.mem_eq,← mem] at args
    change OutputsSlice _ _ [_,_,_] at args
    rw [outputsSlice_cons,outputsSlice_cons,outputsSlice_cons] at args
    exact ⟨args.1,args.2.1,args.2.2.1,trivial⟩
  obtain ⟨e,run,_,out,keep,md⟩ := Record.read_spec [85,86,87] addr one
    (by decide) (by decide) (by decide) (by decide) (by change COO.width M+3 < 2^w; omega)
    query_length data valid
  refine ⟨_,dim.seq (go.seq (run.seq (exec_word (dst := 0) (Nat.two_pow_pos _)))),rfl,
    (keep 88 (by decide) (by decide)).trans (me.trans edges),
    (keep 89 (by decide) (by decide)).trans (ve.trans vertices),out,
    md.trans (mem.trans frame.mem_eq),valid⟩

def capture : Code real 92 :=
  .seq (.op (.load 91 14)) <| .seq (.op (.const 90 (.word 3))) <|
  .seq (.op (.alu .wordAdd 90 ![14,90])) (.op (.load 90 90))

def low := Registers.initial (by decide : 24 ≤ 92)

private theorem capture_spec (ptr : s.regs 14 = .inl p) (scale : s.mem p = .inl b)
    (kept : s.mem (p+3) = .inl k) (room : p+3 < 2^w) (hb : b < 2^w) (hk : k < 2^w) :
    ∃ t, Exec w capture s t 4 ∧ t.regs 90 = .inl k ∧ t.regs 91 = .inl b ∧
      (∀ j : Fin 92, j.val < 90 → t.regs j = s.regs j) ∧ view low t = view low s := by
  let t := (((s.set 91 (.inl b)).set 90 (.inl 3)).set 90 (.inl (p+3))).set 90 (.inl k)
  have run : Exec w capture s t 4 := by
    unfold capture
    exact thenDo 3 (exec_read ptr scale (by omega) (decide_eq_true hb)) <|
      thenDo 2 (exec_word (by omega : 3 < 2^w)) <|
      thenDo 1 (exec_wordAdd (u := p) (v := 3) (by exact ptr) rfl room) <|
      exec_read (a := p+3) rfl (by exact kept) room (decide_eq_true hk)
  have keep (j : Fin 92) (hj : j.val < 90) : t.regs j = s.regs j := by
    have ne : j ≠ 90 := by simp [Fin.ext_iff]; omega
    have diff : j ≠ 91 := by simp [Fin.ext_iff]; omega
    simp [t,Data.set,ne,diff]
  refine ⟨_,run,rfl,rfl,keep,?_⟩
  have eq : t.regs ∘ low = s.regs ∘ low := funext fun j => keep _ (show j.val < 90 by omega)
  unfold Registers.view
  rw [eq]
  rfl

def collect : Code real 92 := .seq read (.seq (rename low prepareSigns) capture)
def collectTime (m b : ℕ) := 19+(71*m+4*b+117+4)

structure Measured (m n k b : ℕ) (s : Data real 92) : Prop where
  edges : s.regs 88 = .inl m
  vertices : s.regs 89 = .inl n
  kept : s.regs 90 = .inl k
  scale : s.regs 91 = .inl b

omit [DecidableEq V] in
theorem collect_spec {wide : 2^1 < 2^w}
    (input : OutputsSlice s.mem 0 (encoded G u v ε))
    (room : COO.width M+N+3 < 2^w) (width : inputWidth B N M ≤ w) :
    InputFits w (encoded G u v ε) ∧
    ∃ t, ExecWithin w collect s t (collectTime M B) ∧
      Online.Buffer.Input (signSource w wide) signSlots G.tableStart (signCount B N) (view low t) ∧
      G.Prepared (view low t) s.mem ∧ Measured M N A B t ∧ queryRegs u v ε t := by
  obtain ⟨d,read,zero,edges,vertices,args,mem,valid⟩ := read_spec input room
  obtain ⟨graph,_⟩ := splitCells input
  rw [← mem] at graph
  obtain ⟨fits,_,a,setup,ready,data⟩ :=
    G.prepare_from (signSource w wide) (view low d) zero graph width
  obtain ⟨z,run,eq,rest⟩ := invokeWithin (x := d) (by decide : 24 ≤ 92) setup
  change view low z = a at eq
  subst a
  have stored := data.cells
  rw [preparedCells_eq] at stored
  change OutputsSlice _ _ (Sum.inl B :: Edges.reducedEnc.encode (Edges.reduced G.indexed G.liveIndex)) at stored
  rw [Edges.reduced_cells,COO.compressed,index_cells,List.cons_append,
    outputsSlice_cons,outputsSlice_cons,outputsSlice_cons,outputsSlice_cons] at stored
  have hk : A ≤ M := Fintype.card_le_of_injective _ Subtype.val_injective
  have hb : B < 2^w := by
    have signs := G.normalized_input.sign_fit
    rw [Cslib.WordRAM.Fits,zero_add] at signs
    have fit := (input_space hk signs).2.1
    exact (Nat.lt_succ_self _).trans (fit.trans_le (Nat.pow_le_pow_right (by decide) width))
  have top : COO.height M-1+3 < 2^w := by unfold COO.width at room; omega
  have small : A < 2^w := by unfold COO.width COO.height COO.weights COO.columns at room; omega
  obtain ⟨t,go,k,b,keep,state⟩ := capture_spec (s := z) data.ptr.graph stored.1 stored.2.2.2.1 top hb small
  refine ⟨⟨?_,Record.Valid.append fits.2 valid⟩,_,read.within.seq (run.seq go.within),
    by rw [state]; exact ready,?_,⟨(keep _ (by decide)).trans ((rest _ (by decide)).trans edges),
      (keep _ (by decide)).trans ((rest _ (by decide)).trans vertices),k,b⟩,?_⟩
  · rw [encoded,List.length_append,rawCells_length,query_length]
    omega
  · rw [state,← mem]
    exact data
  unfold queryRegs
  rw [keep _ (by decide),keep _ (by decide),keep _ (by decide),rest _ (by decide),
    rest _ (by decide),rest _ (by decide)]
  exact args

end GraphAlgorithms.Congestion.Network.MaxFlow.Fixed
