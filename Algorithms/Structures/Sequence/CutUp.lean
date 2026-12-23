module
public import Algorithms.Structures.Sequence.CutCat

/-! Rebuild the two sides of a split. Both joins reuse the same stack space. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathCut
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}

variable {d : Split α}

def ascendOne : Code real 40 :=
  .seq (Record.pop 24 1 [37,38]) <|
  .seq (.op (.copy 25 24)) <| .seq (attach 37 35 35) (attach 36 38 36)

structure Result (w b : ℕ) (a : Layout α) (f : Guide α) (t : Spine.State) (p : ℕ)
    (d : Split α) : Prop where
  ready : Ready w b a f t
  left : Held a f t d.left
  right : Held a f t d.right
  fst : d.left.Indexed f
  snd : d.right.Indexed f
  lp : t.regs 35 = .inl (rootAddr a d.left)
  rp : t.regs 36 = .inl (rootAddr a d.right)
  sp : t.regs 24 = .inl p

structure Returned (w b : ℕ) (a : Layout α) (g f : Guide α) (s t : Spine.State)
    (p stop : ℕ) (xs : List α) (d : Split α) : Prop extends Result w b a f t p d where
  edits : Effect a b xs g f s t p stop
  regs : ∀ n : Fin 40, n = 33 ∨ n = 39 → t.regs n = s.regs n

theorem ascendOne_spec [DecidableEq α] (ok : Result w b a g s (p+2) d)
    (low : limit a b ≤ p) (room : p+2*b < 2^w) (fit : p+2 < 2^w)
    (frame : Saved a s p l r) (lh : Held a g s l) (rh : Held a g s r)
    (eq : xs = (l.keys ++ d.left.keys) ++ (d.right.keys ++ r.keys))
    (nd : xs.Nodup) (len : xs.length < 2^b) :
    ∃ t f, ExecWithin w ascendOne s t (550*b+35) ∧
      Returned w b a g f s t p (p+2*b) xs (d.rebuild l r) := by
  subst xs
  have sizes := len
  simp only [List.length_append] at sizes
  have sl : Sized b l := by unfold Sized; omega
  have sr : Sized b r := by unfold Sized; omega
  have packed : Record.Packed s p [.inl (rootAddr a l),.inl (rootAddr a r)] :=
    ⟨frame.1,frame.2,trivial⟩
  have one : s.regs 1 = .inl 1 := ok.ready.init.setup.one
  obtain ⟨u,e,ptr,regs,keep,mem⟩ := Record.pop_spec [37,38] (p := p) ok.sp one
    (by decide) (by decide) (by decide) (by decide) fit rfl packed
    (by simp [Record.Valid,admissible,sl.addr ok.ready.arena,sr.addr ok.ready.arena])
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at regs
  let v := u.set 25 (.inl p)
  have cp := exec_copy (dst := 25) ptr (by omega : p < 2^w)
  have stable (n : Fin 40) (hn : n.val < 24 ∨ n = 33 ∨ n = 35 ∨ n = 36 ∨ n = 39) :
      v.regs n = s.regs n := by
    simp [v,Data.set,show n ≠ 25 by omega,keep n (by omega) (by simp; omega)]
  have ready : Ready w b a g v := sameRegs ok.ready mem (fun n hn => stable n (by omega))
  let L := (l.cat d.left).1
  let R := (d.right.cat r).1
  have dis : (L.keys ++ R.keys).Nodup := by simpa only [L,R,Rope.cat_keys] using nd
  have short : (L.keys ++ R.keys).length < 2^b := by simpa only [L,R,Rope.cat_keys] using len
  obtain ⟨_,_,apart,_,_,size⟩ := Splits.parts (xs := L.keys) (ys := R.keys) (.inl rfl) dis
  obtain ⟨nl,nr,_⟩ := List.nodup_append.mp nd
  rw [List.length_append] at len
  obtain ⟨y,f,first,out⟩ := attach_spec (i := 37) (k := 35) ready ptr rfl low room
    (j := 35) (by decide) (by decide) regs.1 ((stable 35 (by decide)).trans ok.lp)
    (lh.frame mem) (ok.left.frame mem) nl (by omega)
  have sub : (d.right.keys ++ r.keys).Disjoint L.keys := by
    simpa only [R,Rope.cat_keys] using apart.symm
  have right := out.edits.held (r := d.right) (ok.right.frame mem)
    (by unfold Sized; omega) (fun _ h => sub (List.mem_append_left _ h))
  have endR := out.edits.held (r := r) (rh.frame mem) sr (fun _ h => sub (List.mem_append_right _ h))
  obtain ⟨t,q,second,res⟩ := attach_spec (i := 36) (j := 38) (k := 36) out.ready
    out.sp out.base low room (by decide) (by decide)
    ((out.regs 36 (by decide) (by decide)).trans ((stable 36 (by decide)).trans ok.rp))
    ((out.regs 38 (by decide) (by decide)).trans regs.2.1) right endR nr (by omega)
  have eff : Effect a b (L.keys ++ R.keys) g q s t p (p+2*b) :=
    (Effect.same (s := s) (t := v) mem).trans
      ((out.edits.mono (List.subset_append_left ..) le_rfl le_rfl).trans
        (res.edits.mono (List.subset_append_right ..) le_rfl le_rfl))
  simp only [L,R,Rope.cat_keys] at eff
  refine ⟨t,q,(e.within.seq (cp.within.seq (first.seq second))).mono (by simp; omega),
    ⟨⟨res.ready,res.edits.held out.held (show Sized b L by unfold Sized; omega) apart,res.held,
      res.edits.index out.index apart,res.index,
      (res.regs 35 (by decide) (by decide)).trans out.ptr,res.ptr,res.sp⟩,eff,?_⟩⟩
  intro n hn
  exact (res.regs n (by omega) (by omega)).trans
    ((out.regs n (by omega) (by omega)).trans (stable n (by omega)))

end RAMLib.Algebraic.PathCut
