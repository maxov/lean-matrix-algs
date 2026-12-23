module
public import Algorithms.Structures.Sequence.CutTrace

/-! Read the height from the root pointer and execute the split loops. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathCut
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}

def prepare : Code real 40 :=
  .seq (.op (.copy 33 24)) <|
  .seq (.op (.alu .wordSub 26 ![15,20])) (.op (.alu .wordDiv 26 ![26,2]))

def splitTree : Code real 40 :=
  .seq prepare (Unwind.code (belowLength 0 26) (belowLength 33 24) descendOne leaf ascendOne)

theorem prepare_spec (ok : Ready w b a g s) (ht : h < b)
    (ptr : s.regs 15 = .inl (address a x)) (sp : s.regs 24 = .inl p) (room : p < 2^w) :
    ∃ u, Exec w prepare s u 3 ∧ Ready w b a g u ∧ u.mem = s.mem ∧
      u.regs 33 = .inl p ∧ u.regs 26 = .inl h ∧
      ∀ n, n ≠ 33 → n ≠ 26 → u.regs n = s.regs n := by
  have fit := (address_fit ok.arena ht x).2
  obtain ⟨pos,wide⟩ := stride_fit ok ht x
  have base : s.regs 20 = .inl a.start := ok.base
  have step : s.regs 2 = .inl (2*a.size) := ok.init.setup.step
  let v := address a x - a.start
  let t := ((s.set 33 (.inl p)).set 26 (.inl v)).set 26 (.inl (v/(2*a.size)))
  have keep (n : Fin 40) (h1 : n ≠ 33) (h2 : n ≠ 26) : t.regs n = s.regs n := by
    simp [t,Data.set,h1,h2]
  exact ⟨t,thenDo 2 (exec_copy sp room) <|
    thenDo 1 (exec_wordSub (i := address a x) (j := a.start)
      (by exact ptr) (by exact base) fit (Nat.le_add_right _ _)) <|
    exec_wordDiv (i := v) (j := 2*a.size) rfl (by exact step) (by omega) wide pos,
    sameRegs ok rfl (fun n hn => keep n (by omega) (by omega)),rfl,rfl,
    congrArg Sum.inl (row a x),keep⟩

theorem splitTree_spec [DecidableEq α] (ok : Ready w b a g s)
    (tree : Holds a g s x) (ptr : s.regs 15 = .inl (address a x)) (pos : s.regs 34 = .inl i)
    (nd : x.keys.Nodup) (len : x.items.length < 2^b) (atI : i ≤ x.items.length)
    (sp : s.regs 24 = .inl p) (low : limit a b ≤ p) (room : p+4*b < 2^w) :
    ∃ t f, ExecWithin w splitTree s t (800*b^2) ∧
      Result w b a f t p (x.divide i) ∧ Effect a b x.keys g f s t p (p+4*b) ∧
      t.regs 39 = s.regs 39 := by
  have ht := Rope.height_lt x len
  obtain ⟨u,e,ready,mem,bot,depth,keep⟩ := prepare_spec ok ht ptr sp (by omega)
  obtain ⟨t,f,run,out⟩ := traversal ready (tree.frame mem)
    ((keep 15 (by decide) (by decide)).trans ptr) ((keep 34 (by decide) (by decide)).trans pos)
    nd len atI ((keep 24 (by decide) (by decide)).trans sp) bot depth low le_rfl (by omega)
  have done := wordLt_eval (by omega : p < 2^w) (by omega : p < 2^w)
    ((out.regs 33 (by decide)).trans bot) out.sp
  refine ⟨t,f,(e.within.seq (run.execute (done.trans (by simp)))).mono ?_,out.toResult,
    (Effect.same (s := s) mem).trans (out.edits.mono (List.Subset.refl _) le_rfl (by omega)),
    (out.regs 39 (by decide)).trans (keep 39 (by decide) (by decide))⟩
  have m := Nat.mul_le_mul_left (550*b+224) ht.le
  have bp : 1 ≤ b := by omega
  have := Nat.mul_le_mul_left b bp
  unfold budget
  nlinarith

end RAMLib.Algebraic.PathCut
