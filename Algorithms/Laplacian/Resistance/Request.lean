import Algorithms.Laplacian.Resistance.Parameters
import Computation.Random.Online.Simulation.Terminal
import Mathlib.Tactic.FinCases

/-! The only parameters following the graph are confidence K and inverse
accuracy Y. Read the dimensions and save all four words above the private
register bank. The two input words are then available as workspace. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance.Request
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

/-- Run a parameter reader in the high registers. It may also convert
the input cells for the initialized program in the low register bank. -/
theorem loadBank {reader : Block} {T : ℕ} {xs ys : Cells} (d : Dimensions) (le : 56 ≤ r)
    (go : ∀ s : D, s.regs 0 = .inl 0 → s.mem = (initialState 32 xs).mem →
      ∃ t, Exec w reader s t T ∧ t.mem = (initialState 32 ys).mem ∧
        ∀ i : Fin 4, t.regs (Registers.initial (by decide : 4 ≤ 24) i) =
          .inl (Dimensions.bank.args d i)) :
    ∃ t, Exec w (Registers.rename (bankSlots le) reader) (initialState r xs) t T ∧
      Linked Dimensions.bank d (by omega : 32 ≤ r) (initialState 32 ys) t := by
  let x := initialState r xs
  let a := bankSlots le
  obtain ⟨u,run,mem,words⟩ := go (Registers.view a x) rfl rfl
  refine ⟨_,Registers.exec a run,?_,?_⟩
  · have eq : (Registers.merge a x u).regs ∘ Registers.initial (by omega : 32 ≤ r) =
        (initialState 32 ys).regs := by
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

theorem measure_spec (d : Dimensions) (G : Graph d.n d.m) (le : 56 ≤ r)
    (hn : d.n < 2^w) (hk : d.K < 2^w) (hy : d.Y < 2^w) (room : COO.width d.m+2 < 2^w) :
    let xs := request G d.K d.Y
    ∃ t, Exec w (measure le) (initialState r xs) t 15 ∧
      Linked Dimensions.bank d (by omega : 32 ≤ r) (initialState 32 xs) t := by
  apply loadBank d le (reader := read)
  intro s zero mem
  obtain ⟨t,run,eq,words⟩ := read_spec (G := G) (K := d.K) (Y := d.Y)
    zero (by rw [mem]; exact initial_slice _) hn hk hy room
  exact ⟨t,run,eq.trans mem,words⟩

end GraphAlgorithms.Graph.Resistance.Request
