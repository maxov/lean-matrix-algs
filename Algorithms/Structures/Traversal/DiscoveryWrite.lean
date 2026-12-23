module
public import Algorithms.Structures.Traversal.DiscoveryMark

/-! On first visit, schedule one expansion and optionally save the event. The growing answer occupies the interval immediately below the directory. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.Discovery
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence
variable {V α β : Type} [DecidableEq V] {w n p : ℕ} {s t u : Data real 24}
variable {P : Search V α β} {l : Layout V α β} {A : Finset V}
    {x : α} {xs hs : List α} {ys : List (ℕ ⊕ ℝ)}

def save : Code real 24 := .branch (belowLength 0 16) (Record.prepend 7 1 [8,9,10,11]) .skip

def emit (l : Layout V α β) (b : Option β) := b.toList.flatMap l.encode

theorem Ready.save (h : Ready P l A hs p ys s) (fit : Fits P l w) (input : Loaded P l x s)
    (space : l.low+4 ≤ p) :
    let zs := emit l (P.report x)
    ∃ t q, ExecWithin w Discovery.save s t 9 ∧ Ready P l A hs q (zs ++ ys) t ∧
      q+zs.length = p ∧ Effect l s t := by
  have bit : flag (P.report x) < 2^w := by
    have := fit.one
    unfold flag
    split <;> omega
  have test := wordLt_eval (Nat.two_pow_pos w) bit h.fixed.zero input.flagAt
  cases eq : P.report x with
  | none => exact ⟨s,p,⟨2,by decide,.branch_neg (test.trans (by simp [eq,flag])) .skip⟩,h,rfl,.refl _⟩
  | some y =>
    let q := p-4
    have sum : q+4 = p := by unfold q; omega
    have high := h.high
    have room : p < 2^w := (Nat.le_add_right p _).trans_lt
      ((high.trans (fit.middle.trans (fit.upper.trans fit.endAt))).trans_lt fit.bound)
    have valid : Record.Valid w (item P l x) :=
      fun v hv => fit.row_valid x v (.tail _ (.tail _ hv))
    have sz : q+([8,9,10,11] : List (Fin 24)).length = p := sum
    obtain ⟨t,run,cursor,out,fr⟩ := Record.prepend_spec (p := q) (ptr := 7) (one := 1)
      (s := s) (tail := ys) [8,9,10,11] (by rw [h.out.1,sz]) h.fixed.one (by decide)
      (by decide) (by rw [sz]; exact room) input.values valid (by rw [sz]; exact h.out.2)
    have eff : Effect l s t := fr.mono (by simp [scratch])
      (Set.Ico_subset_Ico (show l.low ≤ q by omega) (sz.le.trans
        ((Nat.le_add_right p _).trans (high.trans (fit.middle.trans fit.upper)))))
    have len : (item P l x).length = 4 := by simp [item,fit.len]
    simp only [emit,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      fit.report x y eq]
    refine ⟨t,q,⟨9,le_rfl,.branch_pos (test.trans (by simp [eq,flag])) run⟩,
      ⟨h.fixed.keep fit eff,Column.frame h.dir fr ?_,Stack.Holds.keep h.stack
        (fr.reg _ (by decide)) ?_,⟨cursor,out⟩,by unfold q; omega,?_,h.room⟩,by omega,eff⟩
    · intro v
      simp; omega
    · intro j lo _
      have := fit.middle
      exact fr.mem _ (by simp; omega)
    rw [List.length_append,len]
    omega

def expand : Code real 24 := .seq (Stack.pushLink 4 1 18) save

theorem Ready.expand (h : Ready P l A hs p ys s) (fit : Fits P l w) (input : Loaded P l x s)
    (head : s.regs 18 = .inl (Stack.link l.addr (P.expand (P.target x)).head?))
    (space : l.low+4 ≤ p) (free : l.stack+hs.length < l.table)
    (room : l.stack+(Search.push (P.expand (P.target x)).head? hs).length ≤ l.table) :
    let zs := emit l (P.report x)
    ∃ t q, ExecWithin w Discovery.expand s t 12 ∧
      Ready P l A (Search.push (P.expand (P.target x)).head? hs) q (zs ++ ys) t ∧
      q+zs.length = p ∧ Effect l s t := by
  obtain ⟨u,run,stack,fr⟩ := Stack.Holds.pushLink h.stack h.fixed.one (by decide)
    (by decide) head ((room.trans fit.endAt).trans_lt fit.bound) fit.one fit.addr
  have eff : Effect l s u := fr.mono (by simp [scratch]) (by
    have := fit.lo
    have := fit.middle
    simp
    omega)
  have z : Ready P l A _ p ys u := ⟨h.fixed.keep fit eff,
    Column.frame h.dir fr (fun v => by have := fit.dir v; simp; omega),stack,
    ⟨(fr.reg _ (by decide)).trans h.out.1,Record.keepSlice h.out.2 (fun j _ lt =>
      fr.mem _ (by have := fit.middle; have := h.high; simp; omega))⟩,h.low,h.high,room⟩
  have inp : Loaded P l x u := input.keep (by
    intro i hi
    exact fr.reg _ (by simp at hi ⊢; rcases hi with rfl|rfl|rfl|rfl|rfl <;> decide))
  obtain ⟨t,q,ex,data,len,e⟩ := z.save fit inp space
  exact ⟨t,q,run.seq ex,data,len,eff.trans e⟩

end RAMLib.Algebraic.Discovery
