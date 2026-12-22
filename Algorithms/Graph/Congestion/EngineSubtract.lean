import Algorithms.Graph.Congestion.EngineSeek

/-! Use the forest scratch region for the cleanup stack and cut list. Reload the amount after the final cut. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical DynamicForest Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence RAMLib.Algebraic.PathLookup
variable {V E : Type} {w b p h j : ℕ} {G : Network V E}
    {s t u : State} {a : Layout V} {f : E → ℝ} {F : Finset E} {D : V → V → Prop}
    {v x y : V} {i : E} {xs : List V} {es : List E} {q k : ℝ} {idx : Index V}
variable {l : LayoutData V E} {pool : Pool V E} {eng : Engine V E} {o : ℕ}
variable [Fintype V]

def buffers : Code real 64 :=
  .seq (.op (.copy 42 51)) <| .seq (.op (.copy 43 51)) (.op (.copy 44 52))

theorem Ready.buffers (h : Ready G w b l eng idx s o) :
    ∃ t, Exec w Extractor.buffers s t 3 ∧
      Machine.Work w b l.tree l.forest l.scratch l.answer idx (bank t) [] ∧
      (∀ i : Fin 64, i ≠ 42 → i ≠ 43 → i ≠ 44 → t.regs i = s.regs i) ∧ t.mem = s.mem := by
  let t := ((s.set 42 (.inl l.scratch)).set 43 (.inl l.scratch)).set 44 (.inl l.answer)
  have space := h.space
  have order := space.order
  have lo := space.active
  have hi := space.work
  have fit := space.cuts.trans_lt space.fit
  have first := exec_copy (dst := 42) h.fixed.scratch (by omega : l.scratch < 2^w)
  have same (i : Fin 64) (a : i ≠ 42) (b : i ≠ 43) (c : i ≠ 44) : t.regs i = s.regs i := by
    simp [t,Data.set,a,b,c]
  refine ⟨t,first.seq ((exec_copy (dst := 43) (a := 51) (n := l.scratch)
    (by exact h.fixed.scratch) (by omega : l.scratch < 2^w)).seq
    (exec_copy (a := 52) (n := l.answer) (by exact h.fixed.answer) (by omega : l.answer < 2^w))),
    ⟨external h.forest (fun _ _ => rfl) ?_,⟨rfl,trivial⟩,rfl,rfl,?_⟩,same,rfl⟩
  · intro i hi
    unfold reserved at hi
    exact same i (by omega) (by omega) (by omega)
  change l.start ≤ l.scratch
  omega

def reduce : Code real 64 :=
  .seq buffers <| .seq (call Machine.subtract) (.op (.load 63 52))

def reduceCost (b d j : ℕ) := Machine.subtractCost b (1+2*d) j + 4

variable [Fintype E]

theorem Ready.reduce (h : Ready G w b l eng idx s o)
    (forest : G.Forest f F) (ok : G.Indexed f F idx D)
    (ptr : s.regs 18 = .inl (l.id x)) (cap : s.regs 40 = .inr k) :
    let res := subtractPath idx b (Fintype.card V) x k
    ∃ t, ExecWithin w Extractor.reduce s t (reduceCost b res.removed.length res.splices) ∧
      Ready G w b l eng res.index t o ∧ t.regs 63 = .inr res.amount ∧
      (∀ i : Fin 64, 45 ≤ i.val → i ≠ 63 → t.regs i = s.regs i) ∧
      ∀ j ≥ l.output, t.mem j = s.mem j := by
  let res := subtractPath idx b (Fintype.card V) x k
  obtain ⟨u,init,work,stable,mem⟩ := h.buffers
  have space := h.space
  have fit := space.cuts.trans_lt space.fit
  obtain ⟨m,out⟩ := Machine.subtract_indexed work forest ok space.size
    (show (bank u).regs 18 = _ from (stable 18 (by decide) (by decide) (by decide)).trans ptr)
    (show (bank u).regs 40 = _ from (stable 40 (by decide) (by decide) (by decide)).trans cap)
    space.work fit
  obtain ⟨v,run,eq,keep⟩ := RAMLib.Registers.invokeWithin (by decide : 45 ≤ 64) (x := u) out.run
  subst m
  have same (i : Fin 64) (hi : 45 ≤ i.val) : v.regs i = s.regs i :=
    (keep i hi).trans (stable i (by omega) (by omega) (by omega))
  have live : Ready G w b l eng res.index v o :=
    h.frame out.work.stored (fun i hi => same i (by omega))
      (fun j lo hi => (out.frame j lo (.inl hi)).trans (congrFun mem j))
  have load := exec_read (dst := 63) (v := .inr res.amount) live.fixed.answer out.amount
    (by omega : l.answer < 2^w) rfl
  refine ⟨_,(init.within.seq (run.seq load.within)).mono ?_,live.regs rfl ?_,by simp [Data.set,res],?_,?_⟩
  · rw [out.count]
    unfold reduceCost; omega
  · intro i hi
    unfold Extractor.stable reserved at hi
    simp [Data.set,show i ≠ 63 by omega]
  · intro i hi ne
    simp [Data.set,ne,same i hi]
  intro j hj
  have order := space.order
  have lo := space.active
  have mid := space.work
  have hi := space.cuts
  have num := out.unique.length_le_card
  exact (out.frame j (show l.start ≤ j by omega) (.inr (by omega))).trans (congrFun mem j)

end GraphAlgorithms.Congestion.Network.Extractor
