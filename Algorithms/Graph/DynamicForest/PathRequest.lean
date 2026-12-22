import Algorithms.Graph.DynamicForest.PathBoot
import Algorithms.Graph.DynamicForest.PathSubtract

/-! Load a source address and budget. The next cell holds the return address below the work stack. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest.Machine
open Classical RAMLib.Sequence RAMLib.Algebraic.PathNode RAMLib.Algebraic.PathLookup
open RAMLib.Algebraic.Spine RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} {a : Layout V} {s t : RAMLib.Algebraic.Spine.State} {P D : V → V → Prop}
    {w b p n : ℕ} {f : V → ℝ} {v x : V} {A : Shelf V} {r : Rope V} {up : V → Option V}
variable {idx : Index V} {z z' : Bank} {k : ℝ} {e : Exposure V}
open RAMLib.Algebraic (belowLength wordLt_eval)
variable {base o : ℕ} {xs : List V} {u y : V}
variable {stop : ℕ} {c : Cleaned V} {m : Bank}

def cutBase (a : Layout V) (b : ℕ) := first a b+3
def cutOutput (a : Layout V) (b : ℕ) := cutBase a b + 1 + a.size

def cutArgs (a : Layout V) (b : ℕ) (x : V) (k : ℝ) : List (ℕ ⊕ ℝ) :=
  [leaf a x,.inr k,.inl (cutOutput a b)]

def cutEntry (a : Layout V) (b : ℕ) (f : V → ℝ) (up : V → Option V) (x : V) (k : ℝ) :=
  forestEntry a b f up (cutOutput a b) (cutArgs a b x k)

def request : Code real 45 :=
  .seq boot <| .seq (RAMLib.Algebraic.Record.read 42 1 [18,40]) <|
  .seq (.op (.alu .wordAdd 43 ![42,1])) (.op (.copy 42 43))

theorem request_spec (labels : V ↪ Fin n) (small : n < 2^b) (width : 2*b+10 ≤ w)
    (f : V → ℝ) (up : V → Option V) (x : V) (k : ℝ)
    (fit : cutOutput (arena b labels) b < 2^w) :
    let a := arena b labels
    ∃ t, Exec w request (cutEntry a b f up x k).data t 25 ∧
      Work w b a (limit a b) (cutBase a b) (cutOutput a b) ⟨up,(Index.init f).paths⟩ t [] ∧
      t.regs 18 = .inl (a.addr 0 x) ∧ t.regs 40 = .inr k ∧
      t.mem (first a b+2) = .inl (cutOutput a b) := by
  let a := arena b labels
  let i := first a b
  have bd : i+3 < 2^w := by
    change i+3+1+a.size < 2^w at fit
    omega
  obtain ⟨u,e,st,ins,ptr,_,out⟩ := forestBoot_spec labels small width f up
    (cutArgs a b x k) (by unfold cutOutput cutBase; omega) fit
  simp only [cutArgs,outputsSlice_cons] at ins
  have packed : RAMLib.Algebraic.Record.Packed u i [leaf a x,.inr k] :=
    ⟨ins.1,ins.2.1,trivial⟩
  have leafFit : a.addr 0 x < 2^w := st.space.bound (some x)
  obtain ⟨m,load,cur,vals,keep,mem⟩ := RAMLib.Algebraic.Record.read_spec (w := w) [18,40]
    ptr st.one (by decide) (by decide) (by decide) (by decide)
    (by change i+2 < 2^w; omega) rfl packed
    (by simp [RAMLib.Algebraic.Record.Valid,admissible,leaf,leafFit])
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at vals
  have one := (keep 1 (by decide) (by decide)).trans st.one
  have add := exec_wordAdd (dst := 43) (u := i+2) cur one bd
  let t := (m.set 43 (.inl (i+3))).set 42 (.inl (i+3))
  have cp := RAMLib.Algebraic.exec_copy (a := 43) (dst := 42) (s := m.set 43 (.inl (i+3)))
    (n := i+3) rfl bd
  have stored := st.external (u := t) (fun j _ => congrFun mem j) (by
    intro j hj
    simp [t,Data.set,show j ≠ 42 by omega,show j ≠ 43 by omega,keep j (by omega) (by simp; omega)])
  exact ⟨t,e.seq (load.seq (add.seq cp)),⟨stored,⟨rfl,trivial⟩,rfl,
    (keep 44 (by decide) (by decide)).trans out,by unfold cutBase first; omega⟩,
    vals.1,vals.2.1,(congrFun mem _).trans ins.2.2.1⟩

def resultPtr : Code real 45 :=
  .seq (.op (.alu .wordSub 43 ![42,1])) (.op (.load 43 43))

def reducePath : Code real 45 := .seq request (.seq subtract resultPtr)

theorem reducePath_size : reducePath.size = 32972 := by rfl

end GraphAlgorithms.DynamicForest.Machine
