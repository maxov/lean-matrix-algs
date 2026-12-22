import Algorithms.Graph.DynamicForest.PathRequest

/-! One flat weighted path reduction, starting with zero registers. Return the amount and the entire cut list through halt. -/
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

open GraphAlgorithms.Congestion.Network

def reduceWidth (b : ℕ) := 2*b+16

theorem cutOutput_fit (labels : V ↪ Fin n) (small : n < 2^b) :
    cutOutput (arena b labels) b + 1 + n < 2^reduceWidth b := by
  have h := arena_room labels small.le (le_refl (2*b+10))
  have pos := Nat.two_pow_pos (2*b+10)
  have le : 2^b ≤ 2^(2*b+10) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold cutOutput cutBase first endLinks reduceWidth
  rw [show 2*b+16 = 2*b+10+6 by omega,pow_add]
  rw [show (arena b labels).size = n from rfl]
  omega

theorem resultPtr_spec (start : z.regs 42 = .inl (base+1)) (one : z.regs 1 = .inl 1)
    (fit : base+1 < 2^w) (cell : z.mem base = .inl o) (bd : o < 2^w) :
    ∃ t, Exec w resultPtr z t 2 ∧ t.regs 43 = .inl o ∧ t.mem = z.mem := by
  have sub := RAMLib.Algebraic.exec_wordSub (dst := 43) start one fit (by omega)
  let m := z.set 43 (.inl base)
  have read := RAMLib.Algebraic.exec_read (dst := 43) (show m.regs 43 = .inl base by simp [m,Data.set])
    (v := .inl o) cell (by omega : base < 2^w) (by simp [admissible,bd])
  exact ⟨_,sub.seq read,by simp [Data.set],rfl⟩

def reductionCells (a : Layout V) (r : Reduction V) :=
  (.inr r.amount : ℕ ⊕ ℝ) :: r.removed.map (leaf a)

variable [Fintype V]

theorem reducePath_spec (root : Rooted P) (rep : Represents P up)
    (positive : ∀ ⦃x y⦄, P x y → 0 < f x)
    (labels : V ↪ Fin (Fintype.card V)) (size : Fintype.card V < 2^b) (x : V) (k : ℝ) :
    let a := arena b labels
    let idx : Index V := ⟨up,(Index.init f).paths⟩
    let r := subtractPath idx b (Fintype.card V) x k
    ∃ j, ExecutesSlice (reduceWidth b) (reducePath.program 43) (cutEntry a b f up x k)
      (reductionCells a r) j ∧ j ≤ subtractCost b r.checks r.splices + 28 := by
  let a := arena b labels
  let idx : Index V := ⟨up,(Index.init f).paths⟩
  let r := subtractPath idx b (Fintype.card V) x k
  have ok : idx.Valid P (fun _ _ => False) f := ⟨rep,(Index.initial _).paths,⟨by simp,by simp⟩⟩
  have wide : 2*b+10 ≤ reduceWidth b := by unfold reduceWidth; omega
  have fit := cutOutput_fit labels size
  change cutOutput a b + 1 + Fintype.card V < 2^reduceWidth b at fit
  have bd : cutOutput a b < 2^reduceWidth b := by omega
  obtain ⟨s,load,work,key,cap,ret⟩ := request_spec labels size wide f up x k bd
  obtain ⟨t,out⟩ := subtract_spec (idx := idx) work root ok size positive key cap le_rfl fit
  have lower : first a b + 3 ≤ cutOutput a b := (Nat.le_succ _).trans (Nat.le_add_right ..)
  have cell := (out.frame (first a b+2) (Nat.le_add_right _ 9) (.inl (by
    change first a b + 2 < first a b + 3; omega))).trans ret
  obtain ⟨u,finish,ptr,mem⟩ := resultPtr_spec (base := first a b+2)
    out.work.start out.work.stored.one (by omega) cell bd
  have pc : reducePath.size < 2^reduceWidth b := by
    rw [reducePath_size]
    exact lt_of_lt_of_le (by decide : 32972 < 2^16)
      (Nat.pow_le_pow_right (by decide) (by unfold reduceWidth; omega))
  obtain ⟨valid,best,_⟩ := ok.drain root size x k
  obtain ⟨pos,cover⟩ := best.residual positive k
  have count : r.removed.length ≤ Fintype.card V :=
    (clean_path size root valid pos cover).count.trans_le (Finset.card_le_univ _)
  have answer : OutputsSlice u.mem (cutOutput a b) (reductionCells a r) := by
    rw [mem,reductionCells,outputsSlice_cons]
    exact ⟨out.amount,out.cuts⟩
  obtain ⟨j,le,step⟩ := out.run
  have run : Exec (reduceWidth b) reducePath (cutEntry a b f up x k).data u (25+(j+2)) :=
    load.seq (step.seq finish)
  have halt := executesSlice_program run 43 pc ptr bd (by
    change cutOutput a b + (reductionCells a r).length ≤ _
    simp only [reductionCells,List.length_cons,List.length_map]; omega) answer (by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|m
      · rfl
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
      exact decide_eq_true (work.stored.space.bound (some v)))
  exact ⟨_,halt,by change 25+(j+2)+1 ≤ subtractCost b (subtractPath idx b (Fintype.card V) x k).checks (subtractPath idx b (Fintype.card V) x k).splices + 28; omega⟩

end GraphAlgorithms.DynamicForest.Machine
