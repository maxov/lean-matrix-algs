module
public import Algorithms.Structures.Sequence.OpenNode

/-! Compose path operations in a shared arena. A block may modify
the paths it consumes and scratch space inside the arena. Other paths
and memory beyond the log buffer survive. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathNode
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup
variable {α : Type} {h b w p : ℕ} {a : Layout α} {s t : Machine}
    {x y z : Tree α h}

variable {g f q : Guide α} {ks ls : List α} {u : Machine}

def limit (a : Layout α) (b : ℕ) := a.buffer b + 3*capacity b

structure Bank (w b : ℕ) (a : Layout α) (g : Guide α) (s : Machine) : Prop where
  init : Start w b a g s
  arena : Arena w b a
  base : s.regs 20 = .inl a.start

structure Edits (a : Layout α) (b : ℕ) (ks : List α) (g f : Guide α) (s t : Machine) : Prop where
  guide : ∀ n k, k ∉ ks → f n k = g n k
  cells : ∀ n < b, ∀ k, k ∉ ks → Same a s t n k
  rest : ∀ j ≥ limit a b, t.mem j = s.mem j

theorem Edits.keep (e : Edits a b ks g f s t) (ok : Present a g s x)
    (ht : h < b) (dis : x.keys.Disjoint ks) : Present a f t x :=
  ⟨ok.lives.frame (fun n hn k hk => e.cells n (hn.trans_lt ht) k (dis hk)),
    ok.inner.frame fun n _ k hk => e.guide n k (dis hk)⟩

theorem Edits.thenDo (e : Edits a b ks g f s t) (d : Edits a b ls f q t u) :
    Edits a b (ks++ls) g q s u := by
  refine ⟨?_,?_,fun j hj => (d.rest j hj).trans (e.rest j hj)⟩
  · intro n k hk
    rw [List.mem_append,not_or] at hk
    exact (d.guide n k hk.2).trans (e.guide n k hk.1)
  intro n hn k hk j lo hi
  rw [List.mem_append,not_or] at hk
  exact (d.cells n hn k hk.2 j lo hi).trans (e.cells n hn k hk.1 j lo hi)

theorem Edits.mono (e : Edits a b ks g f s t) (sub : ks ⊆ ls) : Edits a b ls g f s t :=
  ⟨fun n k hk => e.guide n k (fun h => hk (sub h)),
    fun n hn k hk => e.cells n hn k (fun h => hk (sub h)),e.rest⟩

theorem Edits.same (mem : t.mem = s.mem) : Edits a b ks g g s t :=
  ⟨fun _ _ _ => rfl,fun _ _ _ _ j _ _ => congrFun mem j,fun j _ => congrFun mem j⟩

theorem Bank.frame (ok : Bank w b a g s) (mem : t.mem = s.mem)
    (regs : ∀ i, i.val ≤ 2 ∨ i = 12 ∨ i = 20 ∨ i = 22 → t.regs i = s.regs i) :
    Bank w b a g t :=
  ⟨⟨ok.init.space,⟨(regs 0 (by decide)).trans ok.init.setup.zero,
    (regs 1 (by decide)).trans ok.init.setup.one,(regs 2 (by decide)).trans ok.init.setup.step,
    (regs 12 (by decide)).trans ok.init.setup.pos⟩,(regs 22 (by decide)).trans ok.init.base,
    ok.init.table.frame mem⟩,ok.arena,(regs 20 (by decide)).trans ok.base⟩

theorem Opened.bank {x : Tree α (h+1)} (out : Opened a s t x) (ok : Bank w b a g s) :
    Bank w b a g t :=
  ⟨⟨ok.init.space,⟨(out.regs 0 (by decide)).trans ok.init.setup.zero,
    (out.regs 1 (by decide)).trans ok.init.setup.one,(out.regs 2 (by decide)).trans ok.init.setup.step,
    (out.regs 12 (by decide)).trans ok.init.setup.pos⟩,(out.regs 22 (by decide)).trans ok.init.base,
    after ok.init.table out.rest⟩,ok.arena,(out.regs 20 (by decide)).trans ok.base⟩

theorem Opened.edits {x : Tree α (h+1)} (out : Opened a s t x) :
    Edits a b x.keys g g s t :=
  ⟨fun _ _ _ => rfl,fun n _ => out.outside n,fun j hj =>
    out.rest j (by unfold limit Layout.buffer at hj; omega)⟩

structure Made (w b : ℕ) (a : Layout α) (g f : Guide α) (s t : Machine)
    (x : Tree α h) : Prop where
  bank : Bank w b a f t
  edits : Edits a b x.keys g f s t
  present : Present a f t x
  root : f h x.key = none
  ptr : t.regs 15 = .inl (a.addr h x.key)

def resetCursor : Code real 24 := .op (.copy 12 22)

variable [DecidableEq α]

theorem Committed.reset {us : Log α} (out : Committed w b a g s t x us)
    (ar : Arena w b a) (plan : Guide.Builds g x us)
    (ht : h < b) (short : us.length+1 ≤ capacity b) :
    ∃ u f, Exec w resetCursor t u 1 ∧ Made w b a g f s u x := by
  let u := t.set 12 (.inl (a.buffer b))
  have le := ar.room
  have run := exec_copy (dst := 12) out.result.buffer (by omega : a.buffer b < 2^w)
  have ready : Rope.Installs g (Rope.pack x) us := plan
  have bound := ar.bound h ht x.key
  refine ⟨u,_,run,⟨⟨⟨ar.toSpace,⟨out.result.zero,out.result.one,out.result.step,rfl⟩,
    out.result.buffer,out.table.frame rfl⟩,ar,out.base⟩,⟨?_,?_,?_⟩,
    ⟨out.lives.frame (fun _ _ _ _ _ _ _ => rfl),out.index.1⟩,out.index.2,out.result.root.ptr⟩⟩
  · exact fun n k hk => ready.close.withinKeys.outside hk g n
  · intro n hn k hk j lo hi
    have ne : k ≠ x.key := by rintro rfl; exact hk x.key_mem
    have := slots (a := a) (n := n) (m := h) (.inr ne)
    have := ar.bound n hn k
    exact out.frame j (by omega) (.inl (by omega))
  · intro j hj
    unfold limit at hj
    have ord : a.start ≤ a.buffer b := Nat.le_add_right _ _
    exact out.frame j (.inr (by omega)) (.inr (by omega))


def pair : Code real 24 := .seq binary resetCursor
def triple : Code real 24 := .seq ternary resetCursor

theorem pair_spec (ok : Bank w b a g s)
    (l : s.regs 3 = .inl (a.addr h x.key)) (r : s.regs 4 = .inl (a.addr h y.key))
    (hl : Present a g s x) (hr : Present a g s y) (nd : (x.keys++y.keys).Nodup)
    (len : (x.items++y.items).length < 2^b) :
    ∃ t f, Exec w pair s t 99 ∧ Made w b a g f s t (Tree.two x y) := by
  rw [← Tree.two_items] at len
  obtain ⟨u,e,out⟩ := binary_spec ok.init ok.arena ok.base l r hl hr
    (by rwa [Guide.keys_two]) len
  obtain ⟨t,f,run,ret⟩ := out.reset ok.arena (Guide.build_two hl.inner.keep hr.inner.keep)
    (Rope.height_lt _ len) (by change 3 ≤ capacity b; unfold capacity; omega)
  exact ⟨t,f,e.seq run,ret⟩

theorem triple_spec (ok : Bank w b a g s)
    (l : s.regs 3 = .inl (a.addr h x.key)) (m : s.regs 4 = .inl (a.addr h y.key))
    (r : s.regs 5 = .inl (a.addr h z.key)) (hl : Present a g s x)
    (hm : Present a g s y) (hr : Present a g s z) (nd : (x.keys++(y.keys++z.keys)).Nodup)
    (len : (x.items++(y.items++z.items)).length < 2^b) :
    ∃ t f, Exec w triple s t 131 ∧ Made w b a g f s t (Tree.three x y z) := by
  rw [← Tree.three_items] at len
  obtain ⟨u,e,out⟩ := ternary_spec ok.init ok.arena ok.base l m r hl hm hr
    (by rwa [Guide.keys_three]) len
  obtain ⟨t,f,run,ret⟩ := out.reset ok.arena
    (Guide.build_three hl.inner.keep hm.inner.keep hr.inner.keep)
    (Rope.height_lt _ len) (by change 4 ≤ capacity b; unfold capacity; omega)
  exact ⟨t,f,e.seq run,ret⟩

end RAMLib.Algebraic.PathNode
