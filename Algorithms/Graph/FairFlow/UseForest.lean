import Algorithms.Graph.FairFlow.BootExtractor
import Algorithms.Graph.FairFlow.ForestOutput

/-! Invoke the journaled extractor and decode its result in the space
just released by rollback. Only the local spill and output areas change. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open Traversal Extractor Finset RAMLib.Sequence
open MatrixAlgorithms MatrixAlgorithms.Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Network V E} {A : Finset V} {p q dst w b n : ℕ} {s : D}
local notation "N" => Fintype.card V
local notation "M" => Fintype.card E
local notation "B" => pathWidth V
local notation "W₀" => Extractor.width V E
local notation "L₀" => initialLayout V E
local notation "L₁" => forestLayout G A
variable {bals targets : V → ℝ} {f : E → ℝ}
local notation "logAt" => p+65+2^W₀

def useForest (V E : Type) [Fintype V] [Fintype E] (p q dst : ℕ) : Block :=
  let k := (initialLayout V E).scratch
  .seq (bootForest p (p+65+2^(Extractor.width V E)) k) <|
    .seq (forestCall forestRegs p q k) (readForest V E p dst)

theorem useForest_spec (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1)
    (le : ∀ v, bals v - targets v ≤ (G.induced A).net f v)
    (hb : ∀ v, 0 ≤ bals v) (hr : ∀ v, 0 ≤ targets v)
    (price : sparseCost (G.induced A) bals targets f ≤ n)
    (blank : Reserved G q w s.mem)
    (src : OutputsSlice s.mem (p+65+(L₁).scratch) (payload (G.induced A) L₁ B bals targets f))
    (sep : logAt+2*n ≤ q) (room : q+(L₀).scratch < 2^w)
    (localKeys : LocalTransfers A ((G.induced A).fastExtract bals targets f).entries)
    (size : ((G.induced A).fastExtract bals targets f).entries.length ≤ N+M)
    (enough : ((G.induced A).fastExtract bals targets f).entries.length*3 ≤ 2*n)
    (early : dst+3*((G.induced A).fastExtract bals targets f).entries.length+3 ≤ p) :
    let xs := ((G.induced A).fastExtract bals targets f).entries
    ∃ t, ExecWithin w (useForest V E p q dst) s t (672*n+39*xs.length+90) ∧
      OutputsSlice t.mem dst (localCells A xs) ∧
      (∀ i ∈ ([0,1,22] : List Reg), t.regs i = s.regs i) ∧
      (∀ i, i < dst ∨ logAt+2*n ≤ i → t.mem i = s.mem i) := by
  intro xs
  have positive : 0 < 2^W₀ := Nat.two_pow_pos _
  obtain ⟨u,start,r0,r1,r6,r7,r8,r9,head,keep⟩ := bootForest_spec (p := p) zero
    (by omega : p+65 < 2^w) (by omega : logAt < 2^w) (by omega : (L₀).scratch < 2^w)
  have empty : EmptyForest (G.induced A) L₁ q w u.mem := by
    have pos : 0 < (L₀).scratch := by unfold initialLayout; rw [workspace]; omega
    have rest : EmptyForest G L₀ q w u.mem :=
      EmptyForest.keep blank (fun i lo _ => keep i (by omega)) pos
    exact rest.reuse (G.induced A) _ _
  have input := RAMLib.Algebraic.Record.keepSlice src (other := u.mem)
    (fun i hi _ => keep i (by omega))
  obtain ⟨v,go,out,fr,reg⟩ := borrow forestRegs le hb hr
    (Nat.le_trans (Nat.sub_le _ 1) price) empty head input sep room r0 r1 r6 r7 r8 r9
  have saved (i : Reg) (hi : i ∈ ([0,1,22] : List Reg)) : v.regs i = s.regs i := by
    refine (reg i ?_).trans (Frame.saved start i ?_)
    · simp at hi; rcases hi with rfl|rfl|rfl <;> decide
    simp at hi; rcases hi with rfl|rfl|rfl <;> rfl
  obtain ⟨t,finish,data,safe⟩ := readForest_spec (w := w) (p := p) ((saved 1 (by decide)).trans one)
    localKeys size out (by omega) (by omega) early
  refine ⟨t,(start.seq (go.seq finish)).mono (by unfold xs; omega),data,?_,?_⟩
  · intro i hi
    refine (Frame.saved finish i ?_).trans (saved i hi)
    simp at hi
    rcases hi with rfl|rfl|rfl <;> rfl
  intro i hi
  exact (safe i (by omega)).trans ((fr i (by omega)).trans (keep i (by omega)))

end GraphAlgorithms.Congestion.Network.Regional
