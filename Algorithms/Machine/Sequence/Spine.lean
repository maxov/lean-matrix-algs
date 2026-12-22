module
public import Algorithms.Machine.RAM.Prefix
public import Algorithms.Machine.Sequence.PathBank
public import Algorithms.Machine.Program.Unwind

/-! Use the first 24 registers for tree operations. Registers from
24 on and memory beyond the log buffer hold the traversal state. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.Spine
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}

abbrev State := Data real 40

def low : Fin 24 ↪ Fin 40 := Registers.initial (by decide)

abbrev view (s : State) : Machine := Registers.view low s
abbrev call (c : Code real 24) : Code real 40 := Registers.rename low c

variable {s t u : State} {x y z : Tree α h} {xs ys : List α}

abbrev Ready (w b : ℕ) (a : Layout α) (g : Guide α) (s : State) := Bank w b a g (view s)
abbrev Holds (a : Layout α) (g : Guide α) (s : State) (x : Tree α h) :=
  Present a g (view s) x

def address (a : Layout α) (x : Tree α h) := a.addr h x.key

theorem address_fit (ok : Arena w b a) (ht : h < b) (x : Tree α h) :
    0 < address a x ∧ address a x < 2^w := by
  obtain ⟨pos,hi⟩ := a.range (room_of_space ok.toSpace) h ht x.key
  exact ⟨pos,Nat.lt_of_succ_lt hi⟩

def preserved (s t : State) := ∀ i : Fin 40, 24 ≤ i.val → t.regs i = s.regs i

theorem invoke {c : Code real 24} {n : ℕ} {v : Machine} (e : Exec w c (view s) v n) :
    ∃ t, Exec w (call c) s t n ∧ view t = v ∧ preserved s t :=
  Registers.invoke (by decide : 24 ≤ 40) e

structure Wrote (a : Layout α) (b : ℕ) (xs : List α) (g f : Guide α)
    (s t : State) (p : ℕ) : Prop where
  guide : ∀ n k, k ∉ xs → f n k = g n k
  cells : ∀ n < b, ∀ k, k ∉ xs → Same a (view s) (view t) n k
  below : ∀ j, limit a b ≤ j → j < p → t.mem j = s.mem j

theorem Wrote.keep (e : Wrote a b xs g f s t p) (ok : Holds a g s x)
    (ht : h < b) (dis : x.keys.Disjoint xs) : Holds a f t x :=
  ⟨ok.lives.frame (fun n hn k hk => e.cells n (hn.trans_lt ht) k (dis hk)),
    ok.inner.frame fun n _ k hk => e.guide n k (dis hk)⟩

theorem Wrote.trans (e : Wrote a b xs g f s t p) (d : Wrote a b xs f q t u p) :
    Wrote a b xs g q s u p :=
  ⟨fun n k h => (d.guide n k h).trans (e.guide n k h),
    fun n hn k h j lo hi => (d.cells n hn k h j lo hi).trans (e.cells n hn k h j lo hi),
    fun j hj h => (d.below j hj h).trans (e.below j hj h)⟩

theorem Wrote.mono {p' : ℕ} (e : Wrote a b xs g f s t p) (sub : xs ⊆ ys) (le : p' ≤ p) :
    Wrote a b ys g f s t p' :=
  ⟨fun n k hk => e.guide n k (fun h => hk (sub h)),
    fun n hn k hk => e.cells n hn k (fun h => hk (sub h)),
    fun j hj h => e.below j hj (h.trans_le le)⟩

theorem Wrote.same (mem : t.mem = s.mem) : Wrote a b xs g g s t p :=
  ⟨fun _ _ _ => rfl,fun _ _ _ _ j _ _ => congrFun mem j,fun j _ _ => congrFun mem j⟩

theorem Wrote.ofEdits (e : Edits a b xs g f (view s) (view t)) : Wrote a b xs g f s t p :=
  ⟨e.guide,e.cells,fun j hj _ => e.rest j hj⟩

theorem call_open {x : Tree α (h+1)} (ok : Ready w b a g s)
    (len : x.items.length < 2^b) (nd : x.keys.Nodup) (tree : Holds a g s x)
    (ptr : s.regs 15 = .inl (address a x)) :
    ∃ t, Exec w (call openBranch) s t (cost x.children) ∧ Ready w b a g t ∧
      Children a (view t) x.children ∧ preserved s t ∧ Edits a b x.keys g g (view s) (view t) := by
  obtain ⟨u,run,out⟩ := open_spec ok.arena len tree.lives nd ptr ok.init.setup ok.base
  obtain ⟨t,e,eq,keep⟩ := invoke run
  subst u
  exact ⟨t,e,out.bank ok,out.children,keep,out.edits⟩

end RAMLib.Algebraic.Spine
