module
public import Algorithms.Structures.Sequence.SpineBuild

/-! Represent the result of a rebuild in registers 28 and 29.
A zero second address denotes a single tree. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.Spine
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : State} {x y z : Tree α h} {xs ys : List α}

def Closed (g : Guide α) : Carry α h → Prop
  | .one x => g h x.key = none
  | .pair _ _ => True

structure CarryOut (w b : ℕ) (a : Layout α) (g f : Guide α) (s t : State)
    (c : Carry α h) : Prop where
  ready : Ready w b a f t
  group : Group a f t c
  closed : Closed f c
  ptr : t.regs 28 = .inl (first a c)
  more : t.regs 29 = .inl (second a c)
  edits : Edits a b (groupKeys c) g f (view s) (view t)
  fixed : ∀ i : Fin 40, 24 ≤ i.val → i.val ≤ 27 ∨ 33 ≤ i.val → t.regs i = s.regs i

def output (i j : Fin 40) : Code real 40 :=
  .seq (.op (.copy 28 i)) (.op (.copy 29 j))

theorem output_one {n : ℕ} {c : Code real 40} (e : Exec w c s t n)
    (out : Made w b a g f (view s) (view t) x) (keep : preserved s t)
    (len : x.items.length < 2^b) :
    ∃ u, Exec w (.seq c (output 15 0)) s u (n+2) ∧ CarryOut w b a g f s u (.one x) := by
  let u := (t.set 28 (.inl (address a x))).set 29 (.inl 0)
  have step : Exec w (output 15 0) t u 2 :=
    (exec_copy (a := 15) (show t.regs 15 = _ from out.ptr)
      (address_fit out.bank.arena (Rope.height_lt _ len) x).2).seq
      (exec_copy (n := 0) (by exact out.bank.init.setup.zero) (Nat.two_pow_pos w))
  have regs (i : Fin 40) (hi : i ≠ 28) (hj : i ≠ 29) : u.regs i = t.regs i := by
    simp [u,Data.set,hj,hi]
  exact ⟨u,e.seq step,⟨sameRegs out.bank rfl (fun i h => regs i (by omega) (by omega)),
    out.present.frame rfl,out.root,rfl,rfl,⟨out.edits.guide,out.edits.cells,out.edits.rest⟩,
    fun i hi hj => (regs i (by omega) (by omega)).trans (keep i hi)⟩⟩

def overflow (i j k l : Fin 40) : Code real 40 :=
  .seq (makeTwo i j) <| .seq (.op (.copy 32 15)) <|
  .seq (makeTwo k l) (output 32 15)

variable [DecidableEq α] {v : Tree α h} {i j k l : Fin 40}

theorem overflow_spec (ok : Ready w b a g s) (ht : h < b)
    (p₁ : s.regs i = .inl (address a x)) (p₂ : s.regs j = .inl (address a y))
    (p₃ : s.regs k = .inl (address a z)) (p₄ : s.regs l = .inl (address a v))
    (ids : 24 ≤ j.val ∧ 24 ≤ k.val ∧ k.val < 32 ∧ 24 ≤ l.val ∧ l.val < 32)
    (one : Holds a g s x) (two : Holds a g s y) (three : Holds a g s z) (four : Holds a g s v)
    (nd : ((x.keys++y.keys)++(z.keys++v.keys)).Nodup)
    (len : ((x.items++y.items)++(z.items++v.items)).length < 2^b) :
    ∃ t f, Exec w (overflow i j k l) s t 205 ∧
      CarryOut w b a g f s t (.pair (Tree.two x y) (Tree.two z v)) := by
  obtain ⟨nd1,nd2,dis⟩ := List.nodup_append.mp nd
  rw [List.length_append] at len
  have len1 : (x.items++y.items).length < 2^b := by omega
  have len2 : (z.items++v.items).length < 2^b := by omega
  obtain ⟨u,f,e,left,keep⟩ := makeTwo_spec ok ht p₁ p₂ ids.1 one two nd1 len1
  let d := u.set 32 (.inl (address a (Tree.two x y)))
  have rd : Ready w b a f d := startCall left.bank 32 (by decide) (by decide) _
  have moved (n : Fin 40) (lo : 24 ≤ n.val) (ne : n ≠ 32) : d.regs n = s.regs n := by
    simp [d,Data.set,ne,keep n lo]
  have h1 := Rope.height_lt (Tree.two x y) (by rwa [Tree.two_items] : _ < 2^b)
  have h2 := Rope.height_lt (Tree.two z v) (by rwa [Tree.two_items] : _ < 2^b)
  have firstFit := (address_fit ok.arena h1 (Tree.two x y)).2
  have secondFit := (address_fit ok.arena h2 (Tree.two z v)).2
  have leftEd := left.edits
  rw [Guide.keys_two] at leftEd
  have apart : (x.keys++y.keys).Disjoint (z.keys++v.keys) := fun _ h k => dis _ h _ k rfl
  have lz : z.keys.Disjoint (x.keys++y.keys) := fun _ h => apart.symm (List.mem_append_left _ h)
  have lv : v.keys.Disjoint (x.keys++y.keys) := fun _ h => apart.symm (List.mem_append_right _ h)
  obtain ⟨r,q,run,right,fixed⟩ := makeTwo_spec rd ht
    ((moved k (by omega) (by omega)).trans p₃) ((moved l (by omega) (by omega)).trans p₄)
    (by omega) ((leftEd.keep three ht lz).frame rfl) ((leftEd.keep four ht lv).frame rfl) nd2 len2
  have rightEd := right.edits
  rw [Guide.keys_two] at rightEd
  let t := (r.set 28 (.inl (address a (Tree.two x y)))).set 29 (.inl (address a (Tree.two z v)))
  have wr : Exec w (output 32 15) r t 2 :=
    (exec_copy (n := address a (Tree.two x y)) ((fixed 32 (by decide)).trans rfl) firstFit).seq
      (exec_copy (n := address a (Tree.two z v)) (by exact right.ptr) secondFit)
  have saved : Exec w (.op (.copy 32 15)) u d 1 := exec_copy left.ptr firstFit
  have regs (n : Fin 40) (a : n ≠ 28) (b : n ≠ 29) : t.regs n = r.regs n := by
    simp [t,Data.set,a,b]
  have cur : Holds a f d (Tree.two x y) := left.present.frame rfl
  have both := leftEd.thenDo (t := view u) (u := view r)
    (show Edits a b (z.keys++v.keys) f q (view u) (view r) from
      ⟨rightEd.guide,rightEd.cells,rightEd.rest⟩)
  refine ⟨t,q,e.seq (saved.seq (run.seq wr)),⟨sameRegs right.bank rfl
    (fun n h => regs n (by omega) (by omega)),⟨?_,right.present.frame rfl⟩,
    trivial,rfl,rfl,?_,fun n lo hi => (regs n (by omega) (by omega)).trans
      ((fixed n lo).trans (moved n lo (by omega)))⟩⟩
  · exact (rightEd.keep cur h1 (by rwa [Guide.keys_two])).frame rfl
  · rw [group_pair,Guide.keys_two,Guide.keys_two]
    exact ⟨both.guide,both.cells,both.rest⟩

end RAMLib.Algebraic.Spine
