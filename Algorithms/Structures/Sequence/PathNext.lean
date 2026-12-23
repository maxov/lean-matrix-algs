module
public import Algorithms.Structures.Sequence.ShelfSplice

/-! A second pointer table maps a path endpoint to the next path’s first vertex. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine PathCut
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}
variable {v : α} {d : ℝ} {ls rs : List (α × ℝ)}

variable {A : Shelf α} {next : α → Option α}

def ref (a : Layout α) : Option α → ℕ
  | none => 0
  | some x => a.addr 0 x

def Links (a : Layout α) (p : ℕ) (next : α → Option α) (s : Spine.State) :=
  ∀ x, s.mem (p+a.addr 0 x) = .inl (ref a (next x))

structure SpaceForLinks (w b : ℕ) (a : Layout α) (p : ℕ) : Prop where
  sep : ∀ x, 4*b ≤ a.addr 0 x
  fit : ∀ x, p+a.addr 0 x < 2^w

theorem links_fit {n : ℕ} (labels : α ↪ Fin n) (small : n ≤ 2^b) (wide : 2*b+10 ≤ w) :
    SpaceForLinks w b (arena b labels) (limit (arena b labels) b) := by
  constructor
  · intro x
    have := (labels x).isLt
    have h := Nat.mul_le_mul_left b (by omega : 1 ≤ n)
    simp only [Layout.addr,arena,Nat.mul_one,Nat.zero_mul] at *
    omega
  intro x
  have bound := arena_room labels small wide
  have ix := (labels x).isLt
  simp only [Layout.addr,arena,Nat.zero_mul] at bound ⊢
  omega

theorem Links.keep (links : Links a p next s) (space : SpaceForLinks w b a p)
    (fr : ∀ j ≥ p+4*b, t.mem j = s.mem j) : Links a p next t :=
  fun x => (fr _ (Nat.add_le_add_left (space.sep x) _)).trans (links x)

theorem SpaceForLinks.bound (space : SpaceForLinks w b a p) (x : Option α) :
    ref a x < 2^w := by
  cases x with
  | none => exact Nat.two_pow_pos _
  | some y => exact (Nat.le_add_left _ _).trans_lt (space.fit y)

theorem Live.frame (live : Live w b a A s p) (mem : t.mem = s.mem)
    (regs : ∀ i : Fin 40, i.val ≤ 2 ∨ i = 12 ∨ i = 20 ∨ i = 22 ∨ i = 24 → t.regs i = s.regs i) :
    Live w b a A t p := by
  obtain ⟨g,ok,store⟩ := live.valid
  exact ⟨⟨g,sameRegs ok mem (fun i hi => regs i (by omega)),store.frame mem⟩,
    (regs 24 (by decide)).trans live.stack,live.low,live.room⟩

def follow : Code real 40 :=
  .seq (.op (.alu .wordAdd 18 ![24,16])) (.op (.load 18 18))

theorem follow_spec (live : Live w b a A s p) (space : SpaceForLinks w b a p)
    (links : Links a p next s) (atV : s.regs 16 = .inl (a.addr 0 v)) :
    ∃ t, Exec w follow s t 2 ∧ Live w b a A t p ∧ t.regs 18 = .inl (ref a (next v)) ∧
      t.regs 16 = s.regs 16 ∧ t.regs 39 = s.regs 39 ∧ t.mem = s.mem := by
  let y := s.set 18 (.inl (p+a.addr 0 v))
  have add := exec_wordAdd (dst := 18) live.stack atV (space.fit v)
  have read := exec_read (dst := 18) (show y.regs 18 = .inl (p+a.addr 0 v) from rfl)
    (v := .inl (ref a (next v))) (links v) (space.fit v)
    (by simp [admissible,space.bound (next v)])
  refine ⟨_,add.seq read,live.frame rfl ?_,rfl,rfl,rfl,rfl⟩
  intro n hn
  simp [y,Data.set,show n ≠ 18 by omega]

end RAMLib.Algebraic.PathStore
