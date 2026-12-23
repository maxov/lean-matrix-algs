module
public import Algorithms.Structures.Sequence.ParentWrites
public import Foundations.Sequence.Table

/-! Applying the logs emitted by indexed join and split. The memory
bound includes the entire table and a reusable buffer of triples.
The caller supplies the log contents and two cursor registers. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathLookup
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence
variable {α : Type} {w b : ℕ} {a : Layout α} {s t : State} {g : Guide α}
    {xs : List α} {us : Log α} {P : Guide α → Prop}

def Layout.buffer (a : Layout α) (b : ℕ) := a.start + 2*(b*a.size)
def capacity (b : ℕ) := 4*splitCost b + 2 + (4*(b+2)+1)

structure Space (w b : ℕ) (a : Layout α) : Prop where
  wide : b ≤ w
  room : a.buffer b + 3*capacity b < 2^w

/-- Reserve extra cells beyond the log for clients that also keep a stack. -/
theorem buffer_room (wide : 2*b+10 ≤ w) (small : a.size ≤ 2^b) {extra : ℕ}
    (base : a.start+extra ≤ 512*(2^b*2^b)) : a.buffer b + 3*capacity b + extra < 2^w := by
  have h := Nat.lt_two_pow_self (n := b)
  have sq := Nat.mul_le_mul h.le small
  have self := Nat.mul_le_mul h.le h.le
  have step := Nat.mul_le_mul_left (2^b) (by omega : 1 ≤ 2^b)
  rw [Nat.mul_one] at step
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) wide)
  rw [pow_add,two_mul,pow_add]
  unfold Layout.buffer capacity splitCost Split.levelCost
  rw [Nat.mul_add b,Nat.mul_left_comm b 2,Nat.mul_add b]
  omega

theorem space (wide : 2*b+10 ≤ w) (small : a.size ≤ 2^b)
    (base : a.start ≤ 512*(2^b*2^b)) : Space w b a := by
  exact ⟨by omega,buffer_room wide small (extra := 0) base⟩

structure Prepared (w b : ℕ) (a : Layout α) (g : Guide α) (us : Log α) (s : State) : Prop where
  space : Space w b a
  table : Stored w b a.addr g s
  cursor : Head s (a.buffer b) (a.buffer b + 3*us.length)
  log : LogAt a s (a.buffer b) us

variable [DecidableEq α]

structure Installed (w b : ℕ) (a : Layout α) (g : Guide α) (us : Log α) (s t : State) : Prop where
  run : Exec w applyWrites s t (12*us.length+2)
  table : Stored w b a.addr (g.run us) t
  cursor : Head t (a.buffer b + 3*us.length) (a.buffer b + 3*us.length)
  frame : ∀ j, j < a.start ∨ a.buffer b ≤ j → t.mem j = s.mem j


theorem install (plan : Guide.Plan g xs us P) (nd : xs.Nodup) (len : xs.length < 2^b)
    (short : us.length ≤ capacity b) (init : Prepared w b a g us s) :
    ∃ t, Installed w b a g us s t ∧ P (g.run us) := by
  have high := init.space.room
  obtain ⟨t,e,tab,hd,fr⟩ := apply_spec us init.table (p := a.buffer b) le_rfl (by omega)
    init.cursor init.log (by
      intro u hu
      obtain ⟨lo,hi⟩ := plan.bounded len u hu
      exact ⟨lo,fun x d eq => ⟨(hi x d eq).1,
        (hi x d eq).2.trans_le (Nat.pow_le_pow_right (by decide) init.space.wide)⟩⟩)
  exact ⟨t,⟨e,tab,hd,fr⟩,plan.done nd⟩


variable {l r : Rope α}

theorem fuse (hl : l.Ready g) (hr : r.Ready g) (nd : (l.keys ++ r.keys).Nodup)
    (len : (l.items ++ r.items).length < 2^b)
    (init : Prepared w b a g (l.fuse r).2 s) :
    let z := l.fuse r
    ∃ t, Installed w b a g z.2 s t ∧ z.1.Indexed (g.run z.2) ∧
      z.1.items = l.items ++ r.items ∧ 12*z.2.length+2 ≤ 12*(4*(b+2)+1)+2 := by
  obtain ⟨eq,plan,cost⟩ := Rope.fuse_spec hl hr len
  obtain ⟨t,run,ok⟩ := install plan nd
    (by simpa only [Rope.keys,List.length_map,List.length_append] using len)
    (by unfold capacity; omega) init
  exact ⟨t,run,ok,eq,by omega⟩

theorem chop (hr : r.Ready g) (nd : r.keys.Nodup) {lft rgt : List (α × ℝ)}
    (eq : r.items = lft ++ rgt) (len : r.items.length < 2^b)
    (init : Prepared w b a g (r.chop lft.length).log s) :
    let z := r.chop lft.length
    ∃ t, Installed w b a g z.log s t ∧
      z.left.Indexed (g.run z.log) ∧ z.right.Indexed (g.run z.log) ∧
      z.left.items = lft ∧ z.right.items = rgt ∧
      12*z.log.length+2 ≤ 12*(4*splitCost b+2)+2 := by
  obtain ⟨left,right,plan,cost⟩ := Rope.chop_spec hr nd eq rfl len
  obtain ⟨t,run,ok⟩ := install plan nd (by rwa [Rope.keys,List.length_map])
    (by unfold capacity; omega) init
  exact ⟨t,run,ok.1,ok.2,left,right,by omega⟩

end RAMLib.Algebraic.PathLookup
