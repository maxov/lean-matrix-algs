module
public import Algorithms.Structures.Traversal.DiscoveryRead

/-! Claim an expansion by replacing its head with the visited sentinel. A repeated claim reads zero and leaves the directory unchanged. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.Discovery
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence
variable {V α β : Type} [DecidableEq V] {w n p : ℕ} {s t u : Data real 24}
variable {P : Search V α β} {l : Layout V α β} {A : Finset V}
    {x : α} {xs hs : List α} {ys : List (ℕ ⊕ ℝ)}

def mark : Code real 24 := .seq (loadAt 18 17 2 8) (.op (.store 17 0))

theorem mark_spec (fit : Fits P l w) (h : Fixed P l s) (dir : Directory P l A s)
    (input : Loaded P l x s) :
    ∃ t, Exec w mark s t 3 ∧ Directory P l (insert (P.target x) A) t ∧
      t.regs 18 = .inl (lookup P l A (P.target x)) ∧
      Frame (M := real) {17,18} (Set.Ico l.dir l.stack) s t := by
  let v := P.target x
  let j := l.dir+l.index v
  let u := (s.set 17 (.inl j)).set 18 (.inl (lookup P l A v))
  have load : Exec w (loadAt 18 17 2 8) s u 2 :=
    exec_loadWordAt h.dir input.vertex (fit.cell v)
      (by unfold lookup; split; exact Nat.two_pow_pos _; exact (fit.link _).2) (dir v)
  have d : Column u (fun i => l.dir + l.index i) Sum.inl (lookup P l A) := dir
  obtain ⟨t,store,new,fr⟩ := d.store (v := 0) (x := v) (src := 0) (ptr := 17)
    (fun _ _ eq => fit.inj (Nat.add_left_cancel eq))
    (by simp [u,Data.set,j]) (by simp [u,Data.set,h.zero]) (fit.cell v) (decide_eq_true (Nat.two_pow_pos w))
  have eq : Function.update (lookup P l A) v 0 = lookup P l (insert v A) := by
    funext i
    by_cases e : i = v <;> simp [lookup,e]
  rw [eq] at new
  refine ⟨t,load.seq store,new,(fr.reg _ (by simp)).trans (by simp [u,v,Data.set]),?_,?_⟩
  · intro i hi
    rw [fr.reg i (by simp)]
    simp at hi
    simp [u,Data.set,hi]
  intro i hi
  exact fr.mem i (by rintro rfl; exact hi ⟨Nat.le_add_right ..,fit.dir v⟩)

structure Ready (P : Search V α β) (l : Layout V α β) (A : Finset V)
    (hs : List α) (p : ℕ) (ys : List (ℕ ⊕ ℝ)) (s : Data real 24) : Prop where
  fixed : Fixed P l s
  dir : Directory P l A s
  stack : StackAt l hs s
  out : Output s p ys
  low : l.low ≤ p
  high : p+ys.length ≤ l.dir
  room : l.stack+hs.length ≤ l.table

def readMark : Code real 24 := .seq fetch mark

theorem Ready.readMark (h : Ready P l A (x::hs) p ys s) (fit : Fits P l w) :
    ∃ t, ExecWithin w Discovery.readMark s t 21 ∧
      Ready P l (insert (P.target x) A) (Search.push (l.next x) hs) p ys t ∧
      Loaded P l x t ∧ t.regs 18 = .inl (lookup P l A (P.target x)) ∧ Effect l s t := by
  have room := h.room
  rw [List.length_cons,← Nat.add_assoc] at room
  have mid := fit.middle
  have lo := fit.lo
  have hi := fit.upper
  obtain ⟨u,run,rest,input,fr⟩ := fetch_spec fit h.fixed h.stack room
  have a : Effect l s u := fr.mono (by intro i hi; simp [reads,scratch] at hi ⊢; tauto) (Set.Ico_subset_Ico (lo.trans mid) le_rfl)
  have d : Directory P l A u := Column.frame h.dir fr (fun v bad => (fit.dir v).not_ge bad.1)
  obtain ⟨t,ex,new,head,e⟩ := mark_spec fit (h.fixed.keep fit a) d input
  have b : Effect l u t := e.mono (by intro i hi; simp [scratch] at hi ⊢; tauto) (Set.Ico_subset_Ico lo hi)
  have bound : l.stack+(Search.push (l.next x) hs).length ≤ l.table := by
    cases l.next x <;> simp [Search.push] <;> omega
  refine ⟨t,run.seq ex.within,⟨h.fixed.keep fit (a.trans b),new,Stack.Holds.keep rest
    (e.reg _ (by decide)) (fun j ge _ => e.mem j (fun bad => bad.2.not_ge ge)),
    ⟨(e.reg _ (by decide)).trans ((fr.reg _ (by unfold reads; decide)).trans h.out.1),
     Record.keepSlice h.out.2 ?_⟩,h.low,h.high,bound⟩,input.keep ?_,head,a.trans b⟩
  · intro j _ lt
    have z := lt.trans_le h.high
    exact (e.mem _ (fun bad => z.not_ge bad.1)).trans (fr.mem _ (fun bad => (z.trans_le mid).not_ge bad.1))
  intro i hi
  exact e.reg _ (by simp at hi ⊢; rcases hi with rfl|rfl|rfl|rfl|rfl <;> decide)

end RAMLib.Algebraic.Discovery
