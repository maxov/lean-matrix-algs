module
public import Algorithms.Structures.Sequence.CutDown

/-! Join two neighboring fragments with arbitrary saved argument and result registers. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathCut
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}

def attach (i j k : Fin 40) : Code real 40 :=
  .seq (.seq (.op (.copy 27 i)) (.op (.copy 15 j))) <|
  .seq cat (.op (.copy k 15))

structure Attached (w b : ℕ) (a : Layout α) (g f : Guide α) (s t : Spine.State)
    (p : ℕ) (k : Fin 40) (r : Rope α) : Prop where
  ready : Ready w b a f t
  held : Held a f t r
  index : r.Indexed f
  ptr : t.regs k = .inl (rootAddr a r)
  edits : Effect a b r.keys g f s t p (p+2*b)
  sp : t.regs 24 = .inl p
  base : t.regs 25 = .inl p
  regs : ∀ n : Fin 40, 33 ≤ n.val → n ≠ k → t.regs n = s.regs n

theorem attach_spec [DecidableEq α] {i j k : Fin 40} (ok : Ready w b a g s)
    (sp : s.regs 24 = .inl p) (bottom : s.regs 25 = .inl p)
    (low : limit a b ≤ p) (room : p+2*b < 2^w) (arg : j ≠ 27) (dst : 33 ≤ k.val)
    (left : s.regs i = .inl (rootAddr a l)) (right : s.regs j = .inl (rootAddr a r))
    (lh : Held a g s l) (rh : Held a g s r)
    (nd : (l.keys++r.keys).Nodup) (len : (l.keys++r.keys).length < 2^b) :
    ∃ t f, ExecWithin w (attach i j k) s t (275*b+15) ∧
      Attached w b a g f s t p k (l.cat r).1 := by
  have sz : Sized b (l.cat r).1 := by rwa [Sized,Rope.cat_keys]
  rw [List.length_append] at len
  have sl : Sized b l := by unfold Sized; omega
  have sr : Sized b r := by unfold Sized; omega
  let d := (s.set 27 (.inl (rootAddr a l))).set 15 (.inl (rootAddr a r))
  have copy : Exec w (.seq (.op (.copy 27 i)) (.op (.copy 15 j))) s d 2 :=
    (exec_copy left (sl.addr ok.arena)).seq (exec_copy (n := rootAddr a r)
      (by simp [Data.set,arg,right]) (sr.addr ok.arena))
  have start : Ready w b a g d := startCall (startCall ok 27 (by decide) (by decide) _)
    15 (by decide) (by decide) _
  obtain ⟨u,f,run,out⟩ := cat_spec start sp bottom low room rfl rfl
    (lh.frame rfl) (rh.frame rfl) nd (by rwa [List.length_append])
  let t := u.set k (.inl (rootAddr a (l.cat r).1))
  have keep (n : Fin 40) (ne : n ≠ k) : t.regs n = u.regs n := by simp [t,Data.set,ne]
  have effect : Effect a b (l.cat r).1.keys g f s t p (p+2*b) :=
    (Effect.same (s := s) (t := d) rfl).trans (out.edits.trans (.same (t := t) rfl))
  have store := exec_copy (dst := k) out.ptr (sz.addr ok.arena)
  refine ⟨t,f,?_,⟨startCall out.ready k (by omega) (by omega) _,out.held.frame rfl,
    out.index,by simp [t,Data.set],effect,(keep 24 (by omega)).trans out.sp,
    (keep 25 (by omega)).trans out.base,?_⟩⟩
  · exact (copy.within.seq (run.seq store.within)).mono (by omega)
  intro n hn ne
  rw [keep n ne,out.fixed n hn]
  simp [d,Data.set,show n ≠ 15 by omega,show n ≠ 27 by omega]

end RAMLib.Algebraic.PathCut
