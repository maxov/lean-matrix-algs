import Computation.Memory.Protected
import Algorithms.Graph.Congestion.RegionAction

/-! A measured stack controller. Its only callback is the local
decision on a reachable region of positive remaining depth. A frame
at depth zero needs no graph, mask, random draws or solver call. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [FairRoutine V E]
    {G : Network V E} {ps : List (V → V)} {b k n w H endAt : ℕ} {s t : D}
    {l : Layout n} {e : V ≃ Fin n} {x a : Region V b k} {xs : List (Region V b k)}
    {ys : List (V × List V)} {body : Block}

def Reached (G : Network V E) (ps : List (V → V)) (x : Region V b k)
    (xs : List (Region V b k)) (ys : List (V × List V)) :=
  ∃ i : ℕ, (G.walk ps b k).loop.next^[i] (Worklist.start x) = (xs,ys)

def Preserved (l : Layout n) (endAt : ℕ) (s t : D) :=
  ∀ j, j < l.base ∨ endAt ≤ j → t.mem j = s.mem j

/-- Consecutive regional calls may reuse the workspace while preserving
the outer traversal and any objects above the workspace. -/
theorem Preserved.trans {u : D} (h : Preserved l endAt s t) (g : Preserved l endAt t u) :
    Preserved l endAt s u :=
  fun j hj => (g j hj).trans (h j hj)

theorem Preserved.afterRegs {u : D} (h : Preserved l endAt s t) (mem : u.mem = t.mem) :
    Preserved l endAt s u :=
  fun j hj => (congrFun mem j).trans (h j hj)

structure Active (l : Layout n) (e : V ≃ Fin n) (a : Region V b k)
    (xs : List (Region V b k)) (ys : List (V × List V)) (s : D) : Prop where
  data : Buffers l e (a::xs) ys s
  tail : Pending l xs s
  len : s.regs 2 = .inl a.vertices.card
  fits : Worklist.Fits Region.remaining l.depth (a::xs)

/-- Cursors, constants and the active length survive a local computation.
The mask and the temporary array are free to change. -/
theorem Active.retain (h : Active l e a xs ys s)
    (regs : ∀ i ∈ ([0,1,14,16,18,19,17,2] : List Reg), t.regs i = s.regs i)
    (mem : ∀ j, l.base ≤ j → j < l.mask → t.mem j = s.mem j) :
    Active l e a xs ys t := by
  have lo : l.base ≤ l.out := Nat.le_add_right ..
  have hi : l.out ≤ l.mask := (show l.out ≤ l.pending from Nat.le_add_right ..).trans
    (Nat.le_add_right ..)
  have bound := stack_end (l := l) h.fits.2
  refine ⟨h.data.keep ?_ (fun j hj => mem j (lo.trans hj)),
    Stack.Records.keep h.tail (regs 17 (by decide))
      (fun j hj hj' => mem j hj (hj'.trans_le (bound.trans hi))),
    (regs 2 (by decide)).trans h.len,h.fits⟩
  intro i hi
  exact regs i (by simp at hi ⊢; tauto)

def Answer (G : Network V E) (ps : List (V → V)) (l : Layout n) (e : V ≃ Fin n)
    (a : Region V b k) (s : D) :=
  Decision l e a s (G.expandRegion ps b k a).1 (G.expandRegion ps b k a).2

def Prepares (G : Network V E) (ps : List (V → V)) (l : Layout n) (e : V ≃ Fin n)
    (x : Region V b k) (w H endAt : ℕ) (s : D) (body : Block) : Prop :=
  ∀ a xs ys d, Reached G ps x (a::xs) ys → 0 < a.remaining → a.remaining < 2^w →
    Active l e a xs ys d → d.regs 15 = .inl a.remaining → Preserved l endAt s d →
    ∃ u, ExecWithin w body d u (H*G.regionCharge b k a) ∧ Active l e a xs ys u ∧
      Answer G ps l e a u ∧ Preserved l endAt s u

def prepare (body : Block) : Block := .branch (belowLength 0 15) body (.op (.copy 23 0))

theorem Prepares.step (h : Prepares G ps l e x w H endAt s body)
    (room : l.Fits w) (fits : Worklist.Fits Region.remaining l.depth (a::xs))
    (reach : Reached G ps x (a::xs) ys) (act : Active l e a xs ys t)
    (depth : t.regs 15 = .inl a.remaining) (fr : Preserved l endAt s t) :
    ∃ u, ExecWithin w (prepare body) t u (H*G.regionCharge b k a+3) ∧ Active l e a xs ys u ∧
      Answer G ps l e a u ∧ Preserved l endAt s u := by
  have le := room.bounds
  rw [Worklist.Fits] at fits
  have test := wordLt_eval (Nat.two_pow_pos w) (by omega : a.remaining < 2^w) act.data.zero depth
  by_cases pos : 0 < a.remaining
  · obtain ⟨u,⟨cost,bd,run⟩,out,ans,keep⟩ := h _ _ _ _ reach pos (by omega) act depth fr
    exact ⟨u,⟨cost+1,by omega,.branch_pos (test.trans (by simp [pos])) run⟩,out,ans,keep⟩
  have copy := exec_copy (dst := 23) act.data.zero (Nat.two_pow_pos w)
  let u := t.set 23 (.inl 0)
  refine ⟨u,⟨3,by omega,.branch_neg (test.trans (by simp [pos])) copy⟩,
    act.retain (Frame.savedList copy.within _ (by decide)) (fun _ _ _ => rfl),?_,fr⟩
  rcases a with ⟨_|d,A,tape⟩
  · exact Decision.leaf rfl
  exact False.elim (pos (Nat.succ_pos _))

def controller (body : Block) : Block :=
  Stack.visit 16 17 1 [15,2] (.seq (prepare body) dispatch)

def LoopState (G : Network V E) (ps : List (V → V)) (l : Layout n) (e : V ≃ Fin n)
    (x : Region V b k) (endAt : ℕ) (s : D) (xs : List (Region V b k)) (ys : List (V × List V))
    (t : D) := Live l e xs ys t ∧ Reached G ps x xs ys ∧ Preserved l endAt s t


def stepCost (G : Network V E) (H : ℕ) (a : Region V b k) :=
  H*G.regionCharge b k a+3+(a.vertices.card*27+25)

theorem controller_spec (h : Prepares G ps l e x w H endAt s body)
    (room : l.Fits w) (limit : l.limit ≤ endAt)
    (start : Live l e [x] [] t) (safe : Preserved l endAt s t) :
    ∃ u, ExecWithin w (controller body) t u
        ((H+34)*((3*x.remaining+1)*G.regionSize x.vertices+1)+2) ∧
      Live (b := b) (k := k) l e [] (G.regionResult ps b k x) u ∧ Preserved l endAt s u := by
  let P := LoopState G ps l e x endAt s
  have init : P [x] [] t := ⟨start,⟨0,rfl⟩,safe⟩
  have cost (a : Region V b k) :
      2*([15,2] : List Reg).length + stepCost G H a + 2 ≤ (H+34)*G.regionCharge b k a := by
    have := G.induced_size a.vertices
    rw [Nat.add_mul,stepCost,regionCharge]
    simp only [List.length_cons,List.length_nil]
    omega
  have run := Stack.visit_spec (x := x) (s := t) (w := w) (p := l.base) (G.walk ps b k) descriptor
    16 17 1 [15,2] (.seq (prepare body) dispatch)
    (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ => rfl)
    P (stepCost G H) (G.regionCharge b k) (H+34) cost
    (fun _ _ _ a => ⟨a.1.stack,a.1.data.base,a.1.data.one,stack_room room a.1.fits⟩)
    (fun _ _ _ _ a => descriptor_valid e room a.1.fits)
  have loop := run (by
    rintro a xs ys d v ⟨live,⟨i,reached⟩,before⟩ tail vals fr
    simp only [List.map_cons,List.map_nil,descriptor,List.cons.injEq] at vals
    have act : Active l e a xs ys v := by
      refine ⟨live.data.keep ?_ (fun j _ _ => congrFun fr.mem_eq j),tail,vals.2.1,live.fits⟩
      intro j hj
      apply fr.reg
      simp at hj
      rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    obtain ⟨u,first,ready,ans,keep⟩ := h.step room live.fits ⟨i,reached⟩ act vals.1
      (before.afterRegs fr.mem_eq)
    have next := G.walk_step ps b k (s := (a::xs,ys)) live.fits
    obtain ⟨z,last,out,rest⟩ := dispatch_spec room ready.data ready.tail ready.len ans next
    refine ⟨z,first.seq last,out,⟨i+1,?_⟩,keep.trans (fun j hj => rest j (hj.imp_right limit.trans))⟩
    rw [Function.iterate_succ_apply',reached]
    rfl) init
  dsimp only at loop
  rw [G.walk_result] at loop
  obtain ⟨u,go,out,_,fr⟩ := loop
  exact ⟨u,go.mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ (G.walk_work ps b k x)) _),out,fr⟩

end GraphAlgorithms.Congestion.Network.Traversal
