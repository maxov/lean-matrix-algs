import Algorithms.Laplacian.Sparsification.Final
import Computation.Algebraic.Literal
import Computation.Random.Online.Simulation.Terminal
import Mathlib.Tactic.FinCases

/-! The only parameters following the graph are confidence K and inverse
accuracy Y. Read the dimensions and save all four words above the private
register bank. The two input words are then available as workspace. -/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Machine
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Parameters
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic GraphAlgorithms.Elim.Accelerated Resistance
variable {n m K Y w r : ℕ} {G : Graph n m}

structure Dimensions where
  n : ℕ
  m : ℕ
  K : ℕ
  Y : ℕ

namespace Dimensions
variable (d : Dimensions)

def size := d.n+d.m+d.K+d.Y

def bank : Context Dimensions 4 := ⟨size,fun d => ![d.m,d.n,d.K,d.Y]⟩

theorem args : Word bank Dimensions.n ∧ Word bank Dimensions.m ∧
    Word bank Dimensions.K ∧ Word bank Dimensions.Y := by
  have poly : Growth.Polynomial bank.size size := Growth.Polynomial.input
  exact ⟨Word.arg 1 (poly.mono (g := Dimensions.n) fun d => by unfold size; omega),
    Word.arg 0 (poly.mono (g := Dimensions.m) fun d => by unfold size; omega),
    Word.arg 2 (poly.mono (g := Dimensions.K) fun d => by unfold size; omega),
    Word.arg 3 (poly.mono (g := Dimensions.Y) fun d => by unfold size; omega)⟩

def count := probes d.m d.K
def requested := draws d.n d.m d.K d.Y
def scores := batchEnd d.n d.m d.count
def arena := firstTicket d.scores d.m

theorem count_word : Word bank count := probes_word args.2.1 args.2.2.1
theorem requested_word : Word bank requested :=
  draws_word args.1 args.2.1 args.2.2.1 args.2.2.2
theorem scores_word : Word bank scores := batchEnd_word args.1 args.2.1 count_word
theorem arena_word : Word bank arena := firstTicket_word scores_word args.2.1

theorem final_uniform : Parameters.Uniform bank
    (fun d => finalStage d.scores d.m d.requested d.K) :=
  finalStage_uniform scores_word args.2.1 requested_word args.2.2.1

end Dimensions

def request (G : Graph n m) (K Y : ℕ) : Cells :=
  Edges.graphEnc.encode ⟨n,m,G⟩ ++ [.inl K,.inl Y]

theorem request_fits (G : Graph n m) (hn : n < 2^w) (hk : K < 2^w) (hy : Y < 2^w)
    (room : COO.width m+2 < 2^w) : InputFits w (request G K Y) := by
  refine ⟨by rw [request,List.length_append,graph_length]; exact room.le,?_⟩
  intro i hi
  rcases List.mem_append.mp hi with h|h
  · exact (Edges.graph_fits G hn (by omega)) |>.2 i h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact decide_eq_true hk
  exact decide_eq_true hy

private def read : Block :=
  .seq COO.locate <| .seq (.op (.copy 0 2)) <|
  .seq (.op (.alu .wordAdd 3 ![12,1])) <| .seq (.op (.load 1 14)) <|
  .seq (.op (.load 2 12)) (.op (.load 3 3))

private theorem read_spec {s : D} (zero : s.regs 0 = .inl 0)
    (data : OutputsSlice s.mem 0 (request G K Y)) (hn : n < 2^w)
    (hk : K < 2^w) (hy : Y < 2^w) (room : COO.width m+2 < 2^w) :
    ∃ t, Exec w read s t 15 ∧ t.mem = s.mem ∧
      ∀ i : Fin 4, t.regs (Registers.initial (by decide : 4 ≤ 24) i) =
        .inl (Dimensions.bank.args ⟨n,m,K,Y⟩ i) := by
  obtain ⟨graph,words⟩ := MatrixAlgorithms.split (l := Edges.graphEnc.encode ⟨n,m,G⟩)
    (r := [.inl K,.inl Y]) data
  rw [graph_length,zero_add,outputsSlice_cons,outputsSlice_cons] at words
  obtain ⟨arr,num⟩ := MatrixAlgorithms.split (l := COO.triplesEnc.encode G.coords.triples)
    (r := [.inl n]) graph
  rw [COO.triples_length,zero_add,outputsSlice_cons] at num
  obtain ⟨d,run,h,mem⟩ := COO.locate_spec zero (COO.unpack_arrays (A := G.coords) arr).1
    (by omega : COO.width m < 2^w)
  have cap := room
  unfold COO.width COO.height at cap
  refine ⟨_,run.seq <| thenDo 4 (exec_copy h.len (by omega)) <|
    thenDo 3 (exec_wordAdd (u := COO.width m) (v := 1) (by exact h.w) (by exact h.one) (by omega)) <|
    thenDo 2 (exec_read (a := COO.height m) (v := .inl n) (by exact h.h)
      ((congrFun mem _).trans num.1) (by unfold COO.height; omega) (decide_eq_true hn)) <|
    thenDo 1 (exec_read (a := COO.width m) (v := .inl K) (by exact h.w)
      ((congrFun mem _).trans words.1) (by omega) (decide_eq_true hk))
    (exec_read (a := COO.width m+1) (v := .inl Y) rfl
      ((congrFun mem _).trans words.2.1) (by omega) (decide_eq_true hy)),mem,?_⟩
  intro i
  fin_cases i <;> rfl

def initialState (r : ℕ) (l : Cells) : Data real r :=
  (Cslib.GenericRAM.State.initList (M := real) (.inl 0) l).data

def bankSlots (le : 56 ≤ r) : Fin 24 ↪ Fin r :=
  ⟨fun i => ⟨32+i.val,by omega⟩,by intro i j h; exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

def measure (le : 56 ≤ r) := Registers.rename (bankSlots le) read

theorem measure_spec (d : Dimensions) (G : Graph d.n d.m) (le : 56 ≤ r)
    (hn : d.n < 2^w) (hk : d.K < 2^w) (hy : d.Y < 2^w) (room : COO.width d.m+2 < 2^w) :
    let xs := request G d.K d.Y
    ∃ t, Exec w (measure le) (initialState r xs) t 15 ∧
      Linked Dimensions.bank d (by omega : 32 ≤ r) (initialState 32 xs) t := by
  let x := initialState r (request G d.K d.Y)
  let a := bankSlots le
  obtain ⟨u,run,mem,words⟩ := read_spec (s := Registers.view a x) rfl
    (G := G) (initial_slice _) hn hk hy room
  refine ⟨_,Registers.exec a run,?_,?_⟩
  · have eq : (Registers.merge a x u).regs ∘ Registers.initial (by omega : 32 ≤ r) =
        (initialState 32 (request G d.K d.Y)).regs := by
      funext j
      exact Registers.other a x u _ (fun i bad => by
        have : 32+i.val = j.val := congrArg Fin.val bad
        omega)
    unfold Registers.view
    rw [eq]
    exact congrArg (Data.mk (M := real) (r := 32) _) mem
  intro i j hj
  let t := Registers.initial (by decide : 4 ≤ 24) i
  rw [show j = a t from Fin.ext hj,Registers.read]
  exact words i

def schedule (m r : ℕ) : BatchCode :=
  .seq (.op (.const 0 (.word 0))) <| .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.const 4 (.word (COO.width m)))) <| .seq (.op (.const 13 (.rational (1/2)))) <|
  .seq (.op (.const 14 (.word r))) <| .seq (storeAt 13 10 4 0) (storeAt 14 10 4 1)

theorem schedule_template :
    Template Dimensions.bank (fun d => schedule d.m d.count) := by
  have hm := Dimensions.args.2.1
  have hr := Dimensions.count_word
  have pos : Word Dimensions.bank (fun d => COO.width d.m) := by
    unfold COO.width COO.height COO.weights COO.columns
    parameter_arith
  exact .seq (.op _) (.seq (.op _) (.seq (.word _ pos) (.seq (.op _) (.seq (.word _ hr) (.fixed _)))))

theorem schedule_spec (G : Graph n m) (K Y : ℕ) (room : COO.width m+2 < 2^w) (rows : r < 2^w) :
    ∃ t, Exec w (schedule m r) (initialState 32 (request G K Y)) t 9 ∧
      OutputsSlice t.mem 0 (batchInput G (1/2) r) := by
  refine ⟨_,thenDo 8 (exec_word (Nat.two_pow_pos w)) <|
    thenDo 7 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 6 (exec_word (by omega : COO.width m < 2^w)) <|
    thenDo 5 (exec_rational w (1/2)) <| thenDo 4 (exec_word rows) <|
    (exec_storeFieldAt (a := COO.width m) (i := 0) rfl rfl (by omega) (by decide)
      (x := (((1/2 : ℚ)):ℝ)) rfl).seq
    (exec_storeWordAt (a := COO.width m) (i := 1) rfl rfl (by omega) (by decide) rfl rows),?_⟩
  obtain ⟨data,_⟩ := MatrixAlgorithms.split (l := Edges.graphEnc.encode ⟨n,m,G⟩)
    (r := [.inl K,.inl Y]) (initial_slice (request G K Y))
  apply joinSlices (l := Edges.unitEnc.encode (⟨n,m,G⟩,1/2)) (r := [Sum.inl (β := ℝ) r])
  · apply joinSlices (l := Edges.graphEnc.encode ⟨n,m,G⟩) (r := [Sum.inr (α := ℕ) (1/2)])
    · refine Record.keepSlice data ?_
      intro j _ hj
      rw [zero_add,graph_length] at hj
      simp [Data.write,Data.set,show j ≠ COO.width m by omega,show j ≠ COO.width m+1 by omega]
      rfl
    rw [graph_length,zero_add,outputsSlice_cons]
    exact ⟨by norm_num [Data.write,Data.set],fun i hi => by simp at hi⟩
  rw [unit_length,zero_add,outputsSlice_cons]
  exact ⟨by simp [Data.write,Data.set],fun i hi => by simp at hi⟩

end GraphAlgorithms.Graph.Sparsification.Machine
