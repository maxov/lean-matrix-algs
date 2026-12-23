import Algorithms.Laplacian.Resistance.Tolerances
import Computation.Algebraic.Order

/-!
# Bound the accuracy word before rounding

Use a field comparison on the requested tolerance and 1/(m+1).
This takes eighteen instructions regardless of the outcome. All
registers used by the prefix belong to the argument reader.
-/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Machine.General
open MatrixAlgorithms RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open Resistance Resistance.Request Resistance.Request.Tolerances
variable {n m r w : ℕ} {ε δ : ℝ}

def clipped (m : ℕ) (ε : ℝ) := max ε (1 / ((m : ℝ)+1))

private def threshold : Block :=
  .seq COO.locate <| .seq (.op (.alu .toField 3 ![2])) <|
  .seq (.op (.const 4 (.rational 1))) <| .seq (.op (.alu .add 3 ![3,4])) <|
  .seq (.op (.alu .div 3 ![4,3])) (.op (.load 5 12))

private def clip : Block :=
  .seq threshold (.seq (takeMax 5 3) (.op (.store 12 5)))

private theorem threshold_spec (G : Graph n m) {s : D} (zero : s.regs 0 = .inl 0)
    (cells : OutputsSlice s.mem 0 (input G ε δ)) (cap : COO.width m+2 < 2^w) :
    ∃ t, Exec w threshold s t 15 ∧ t.mem = s.mem ∧ t.regs 0 = .inl 0 ∧
      t.regs 12 = .inl (COO.width m) ∧ t.regs 5 = .inr ε ∧
      t.regs 3 = .inr (1 / ((m : ℝ)+1)) := by
  obtain ⟨graph,last⟩ := MatrixAlgorithms.split (l := Edges.graphEnc.encode ⟨n,m,G⟩)
    (r := [.inr ε,.inr δ]) cells
  rw [graph_length,zero_add,outputsSlice_cons] at last
  obtain ⟨arr,_⟩ := MatrixAlgorithms.split (l := COO.triplesEnc.encode G.coords.triples)
    (r := [.inl n]) graph
  obtain ⟨d,run,h,mem⟩ := COO.locate_spec zero (COO.unpack_arrays (A := G.coords) arr).1
    (by omega : COO.width m < 2^w)
  have hm : m < 2^w := by unfold COO.width COO.height at cap; omega
  refine ⟨_,run.seq <| thenDo 4 (exec_toField h.len hm) <| thenDo 3 exec_one <|
    thenDo 2 (exec_add (x := (m:ℝ)) (y := 1) rfl rfl) <|
    thenDo 1 (exec_div (x := 1) (y := (m:ℝ)+1) rfl rfl (by positivity))
      (exec_read (a := COO.width m) (v := .inr ε) (by exact h.w)
        ((congrFun mem _).trans last.1) (by omega) rfl),
    mem,h.zero,h.w,rfl,rfl⟩

private theorem change_first (xs : Cells) (a b c : ℕ ⊕ ℝ) :
    Function.update (fun i => (xs ++ [a,b]).getD i (.inl 0)) xs.length c =
      (fun i => (xs ++ [c,b]).getD i (.inl 0)) := by
  funext i
  by_cases hi : i < xs.length
  · simp [Function.update_of_ne hi.ne,List.getD,List.getElem?_append_left hi]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
  cases j with
  | zero => simp [List.getD]
  | succ j =>
    rw [Function.update_of_ne (by omega)]
    simp only [List.getD,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
    rfl

private theorem clip_spec (G : Graph n m) {s : D} (zero : s.regs 0 = .inl 0)
    (mem : s.mem = (initialState 32 (input G ε δ)).mem) (cap : COO.width m+2 < 2^w) :
    ∃ t, Exec w clip s t 18 ∧ t.regs 0 = .inl 0 ∧
      t.mem = (initialState 32 (input G (clipped m ε) δ)).mem := by
  have data : OutputsSlice s.mem 0 (input G ε δ) := by rw [mem]; exact initial_slice _
  obtain ⟨a,go,same,z,ptr,old,cut⟩ := threshold_spec G zero data cap
  obtain ⟨t,choose,value,keep⟩ := takeMax_spec w old cut
  have addr := (keep.reg 12 (by decide)).trans ptr
  have write := Exec.store (M := real) (k := w) (x := t) (addr := 12) (src := 5)
    (a := COO.width m) (by simp [real,model,address,addr,show COO.width m < 2^w by omega])
    (by simp [real,model,admissible,value])
  refine ⟨_,go.seq (choose.seq write),(keep.reg 0 (by decide)).trans z,?_⟩
  have saved := change_first (Edges.graphEnc.encode ⟨n,m,G⟩) (.inr ε) (.inr δ)
    (.inr (clipped m ε))
  rw [graph_length] at saved
  simp only [Data.write,keep.mem_eq,same,mem,value]
  exact saved

def init (le : 56 ≤ r) : Code real r :=
  .seq (Registers.rename (bankSlots le) clip) (setup le 7)

def initTime (m : ℕ) (ε δ : ℝ) := 18 + cost 7 (clipped m ε) δ

theorem init_spec (G : Graph n m) (le : 56 ≤ r) (he : 0 < ε) (hd : 0 < δ)
    (hn : n < 2^w) (cap : COO.width m+2 < 2^w)
    (hk : Tolerances.round (7/δ) < 2^w) (hy : Tolerances.round (1/clipped m ε) < 2^w) :
    let d := dims n m 7 (clipped m ε) δ
    ∃ t, Exec w (init le) (initialState r (input G ε δ)) t (initTime m ε δ) ∧
      Parameters.Linked Dimensions.bank d (by omega : 32 ≤ r)
        (initialState 32 (request G d.K d.Y)) t := by
  apply loadBank (dims n m 7 (clipped m ε) δ) le (reader := .seq clip (readParameters 7))
  intro s zero mem
  obtain ⟨u,go,z,eq⟩ := clip_spec G zero mem cap
  have pos : 0 < clipped m ε := he.trans_le (le_max_left ..)
  obtain ⟨t,run,out⟩ := readParameters_spec 7 G pos hd z eq hn cap hk hy
  exact ⟨_,go.seq run,out⟩

end GraphAlgorithms.Graph.Sparsification.Machine.General
