module
public import Algorithms.Structures.Sequence.PathNext

/-! Write a forest link, including the null pointer, while preserving the balanced paths. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine PathCut
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}
variable {v : α} {d : ℝ} {ls rs : List (α × ℝ)}

variable {A : Shelf α} {next : α → Option α}

theorem Live.outside (live : Live w b a A s p) (mem : ∀ j < limit a b, t.mem j = s.mem j)
    (regs : ∀ i : Fin 40, i.val ≤ 2 ∨ i = 12 ∨ i = 20 ∨ i = 22 ∨ i = 24 → t.regs i = s.regs i) :
    Live w b a A t p := by
  obtain ⟨g,ok,store⟩ := live.valid
  obtain ⟨ready,wr⟩ := below_limit (xs := []) ok (fun i hi => regs i (by omega)) mem
  refine ⟨⟨g,ready,?_⟩,(regs 24 (by decide)).trans live.stack,live.low,live.room⟩
  intro x
  obtain ⟨r,m,h,size,res⟩ := store x
  refine ⟨r,m,h,size,⟨?_,res.index⟩⟩
  cases r with
  | empty => trivial
  | full c => exact wr.keep res.held size.height (by simp)

def endLinks (a : Layout α) (p : ℕ) := p + a.start + 2*a.size

theorem link_below (a : Layout α) (p : ℕ) (x : α) : p+a.addr 0 x < endLinks a p := by
  have := (a.label x).isLt
  simp only [Layout.addr,endLinks,Nat.zero_mul]
  omega

def setLink : Code real 40 :=
  .branch (belowLength 0 3) (storeAt 4 5 24 3) .skip

def update [DecidableEq α] (next : α → Option α) (src dst : Option α) : α → Option α :=
  match src with
  | none => next
  | some x => fun y => if y = x then dst else next y

theorem setLink_spec [DecidableEq α] {src dst : Option α}
    (live : Live w b a A s p) (space : SpaceForLinks w b a p)
    (links : Links a p next s) (source : s.regs 3 = .inl (ref a src))
    (target : s.regs 4 = .inl (ref a dst)) :
    ∃ t, ExecWithin w setLink s t 3 ∧ Live w b a A t p ∧
      Links a p (update next src dst) t ∧ t.regs 16 = s.regs 16 ∧ t.regs 39 = s.regs 39 ∧
      ∀ j ≥ endLinks a p, t.mem j = s.mem j := by
  obtain ⟨g,ok,_⟩ := live.valid
  have test := wordLt_eval (Nat.two_pow_pos w) (space.bound src)
    (show s.regs 0 = _ from ok.init.setup.zero) source
  cases src with
  | none =>
    exact ⟨s,⟨2,by decide,.branch_neg (test.trans (by simp [ref])) .skip⟩,live,links,rfl,rfl,
      fun _ _ => rfl⟩
  | some x =>
    have pos : 0 < a.addr 0 x := a.positive.trans_le (Nat.le_add_right _ _)
    have e := exec_storeWordAt (tmp := 5) live.stack (show s.regs 3 = .inl (a.addr 0 x) from source)
      (space.fit x) (by decide : (4 : Fin 40) ≠ 5) target (space.bound dst)
    have lo := live.low
    refine ⟨_,⟨3,le_rfl,.branch_pos (test.trans (by simp [ref,pos])) e⟩,
      live.outside ?_ ?_,?_,rfl,rfl,?_⟩
    · intro j hj; simp [Data.write,Data.set,show j ≠ p+a.addr 0 x by omega]
    · intro n hn; simp [Data.write,Data.set,show n ≠ 5 by omega]
    · intro y
      by_cases eq : y = x
      · subst y; simp [Data.write,update]
      have ne : p+a.addr 0 y ≠ p+a.addr 0 x := fun h => eq (a.unique (Nat.add_left_cancel h)).2
      simp only [Data.write,Data.set,Function.update_of_ne ne,update,ite_eq_right eq]; exact links y
    intro j hj
    have := link_below a p x
    simp [Data.write,Data.set,show j ≠ p+a.addr 0 x by omega]

end RAMLib.Algebraic.PathStore
