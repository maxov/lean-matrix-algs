import Algorithms.Matrix.Vector.Update
import Mathlib.Data.Matrix.Mul

/-! Vector kernels with explicit address and register guarantees. All bounds include
the counter initialization, its increments and the terminating test. -/
namespace MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n w p q : ℕ} {s : D} {x y : Vec n}

/-- A pair of indexed loads. The left and right arrays can share a base. -/
def pair (lhs : Reg) : Block := .seq (loadAt 8 10 lhs 3) (loadAt 9 10 5 3)

def loaded (d : D) (a b : ℕ) (u v : ℝ) :=
  ((((d.set 10 (.inl a)).set 8 (.inr u)).set 10 (.inl b)).set 9 (.inr v))

theorem pair_spec {lhs : Reg} {d : D} {i : ℕ} {u v : ℝ} (left : d.regs lhs = .inl p)
    (right : d.regs 5 = .inl q) (idx : d.regs 3 = .inl i)
    (hp : p+i < 2^w) (hq : q+i < 2^w)
    (hx : d.mem (p+i) = .inr u) (hy : d.mem (q+i) = .inr v) :
    Exec w (pair lhs) d (loaded d (p+i) (q+i) u v) 4 := by
  have h := exec_loadFieldAt (tmp := 10) (dst := 8) left idx hp hx
  exact h.seq (exec_loadFieldAt (tmp := 10) (dst := 9) (base := 5) (index := 3)
    (by exact right) (by exact idx) hq hy)

def add : Block := update (.seq (pair 4) (.op (.alu .add 8 ![8,9])))
def subFrom : Block := update (.seq (pair 4) (.op (.alu .sub 8 ![9,8])))
def diagonal (lhs : Reg) : Block := update (.seq (pair lhs) (.op (.alu .mul 8 ![8,9])))
def scaleAt (src : Reg) : Block := update (.seq (loadAt 8 10 src 3) (.op (.alu .mul 8 ![7,8])))
def scale : Block := scaleAt 4

/-- An operation may also use register 10 for a flag. -/
def Binary (op : Block) (f : ℝ → ℝ → ℝ) (cost : ℕ) :=
  readOnly op ∧ ∀ (w : ℕ) (d : D) (u v : ℝ), d.regs 8 = .inr u → d.regs 9 = .inr v →
    ∃ e, Exec w op d e cost ∧ e.regs 8 = .inr (f u v) ∧ Frame {8,10} ∅ d e

theorem binary_one {op : Block} {f : ℝ → ℝ → ℝ}
    (pure : readOnly op) (h : ∀ (w : ℕ) (d : D) (u v : ℝ), d.regs 8 = .inr u → d.regs 9 = .inr v →
      Exec w op d (d.set 8 (.inr (f u v))) 1) : Binary op f 1 := by
  refine ⟨pure,?_⟩
  intro w d u v hu hv
  exact ⟨_,h w d u v hu hv,rfl,(Frame.set ..).mono (by simp) le_rfl⟩

theorem multiply : Binary (.op (.alu .mul 8 ![8,9])) (· * ·) 1 :=
  binary_one rfl (fun _ _ _ _ ha hb => exec_mul ha hb)

/-- A parameter held in a protected register stays live across the
whole traversal, including the two loads before each operation. -/
theorem zipWith_spec {lhs : Reg} {out b : ℕ} {op : Block} {f : ℝ → ℝ → ℝ}
    (pure : readOnly op)
    (operate : ∀ (d : D) (u v : ℝ), Keep s d → d.regs 8 = .inr u → d.regs 9 = .inr v →
      ∃ e, Exec w op d e b ∧ e.regs 8 = .inr (f u v) ∧ Frame {8,10} ∅ d e)
    (head : Bounds s n) (left : s.regs lhs = .inl p) (right : s.regs 5 = .inl q)
    (dest : s.regs 4 = .inl out) (live : Protected lhs)
    (room : out+n ≤ 2^w) (fit : n < 2^w) (hp : p+n ≤ 2^w) (hq : q+n ≤ 2^w)
    (sx : p+n ≤ out ∨ out ≤ p) (sy : q+n ≤ out ∨ out ≤ q)
    (hx : Holds s p x) (hy : Holds s q y) :
    ∃ t, Exec w (update (.seq (pair lhs) op)) s t (1 + (n * (4+b+3+2) + 2)) ∧
      Writes w (update (.seq (pair lhs) op)) s out n ∧
      Holds t out (fun i => f (x i) (y i)) ∧ Keep s t ∧ Outside s t out n := by
  apply update_spec (b := 4+b) head dest fit room
  · simpa [readOnly,pair,loadAt] using pure
  intro j d h
  have xl := (h.keep lhs live).trans left
  have yr := (h.keep 5 (by decide)).trans right
  have first := pair_spec xl yr h.idx (by omega : p+j.val < 2^w) (by omega)
    ((h.rest _ (by omega)).trans (hx j)) ((h.rest _ (by omega)).trans (hy j))
  have livePair : Keep s (loaded d (p+j.val) (q+j.val) (x j) (y j)) := by
    intro l hl
    obtain ⟨_,h8,h9,h10,_⟩ := protected_ne hl
    simp [loaded,Data.set,h8,h9,h10,h.keep l hl]
  obtain ⟨e,run,value,frame⟩ := operate (loaded d (p+j.val) (q+j.val) (x j) (y j))
    (x j) (y j) livePair rfl rfl
  refine ⟨e,first.seq run,value,(frame.reg 3 (by decide)).trans h.idx,?_,frame.mem_eq⟩
  intro l hl
  obtain ⟨_, h8, h9, h10, _⟩ := protected_ne hl
  refine (frame.reg l (by simp [h8,h10])).trans ?_
  simp [loaded, Data.set, h8, h9, h10]

/-- Each source may overlap the destination if no future read is destroyed. -/
theorem zip_spec {lhs : Reg} {out b : ℕ} {op : Block} {f : ℝ → ℝ → ℝ}
    (operate : Binary op f b)
    (head : Bounds s n) (left : s.regs lhs = .inl p) (right : s.regs 5 = .inl q)
    (dest : s.regs 4 = .inl out) (live : Protected lhs)
    (room : out+n ≤ 2^w) (fit : n < 2^w) (hp : p+n ≤ 2^w) (hq : q+n ≤ 2^w)
    (sx : p+n ≤ out ∨ out ≤ p) (sy : q+n ≤ out ∨ out ≤ q)
    (hx : Holds s p x) (hy : Holds s q y) :
    ∃ t, Exec w (update (.seq (pair lhs) op)) s t (1 + (n * (4+b+3+2) + 2)) ∧
      Writes w (update (.seq (pair lhs) op)) s out n ∧
      Holds t out (fun i => f (x i) (y i)) ∧ Keep s t ∧ Outside s t out n :=
  zipWith_spec operate.1 (fun d u v _ => operate.2 w d u v) head left right dest live
    room fit hp hq sx sy hx hy

theorem add_spec (head : Bounds s n) (left : s.regs 4 = .inl p) (right : s.regs 5 = .inl q)
    (fit : n < 2^w) (hp : p+n ≤ 2^w) (hq : q+n ≤ 2^w) (safe : q+n ≤ p ∨ p ≤ q)
    (hx : Holds s p x) (hy : Holds s q y) :
    ∃ t, Exec w add s t (1 + (n * 10 + 2)) ∧
      Writes w add s p n ∧
      Holds t p (x+y) ∧ Keep s t ∧ Outside s t p n :=
  zip_spec (binary_one (f := (· + ·)) rfl (fun _ _ _ _ ha hb => exec_add ha hb)) head left right left
    (by decide) hp fit hp hq (by omega) safe hx hy

theorem subFrom_spec (head : Bounds s n) (left : s.regs 4 = .inl p) (right : s.regs 5 = .inl q)
    (fit : n < 2^w) (hp : p+n ≤ 2^w) (hq : q+n ≤ 2^w) (safe : q+n ≤ p ∨ p ≤ q)
    (hx : Holds s p x) (hy : Holds s q y) :
    ∃ t, Exec w subFrom s t (1 + (n * 10 + 2)) ∧
      Writes w subFrom s p n ∧
      Holds t p (y-x) ∧ Keep s t ∧ Outside s t p n :=
  zip_spec (binary_one (f := fun u v => v-u) rfl (fun _ _ _ _ ha hb => exec_sub hb ha)) head left right left
    (by decide) hp fit hp hq (by omega) safe hx hy

theorem diagonal_spec {lhs : Reg} {out : ℕ} (head : Bounds s n)
    (left : s.regs lhs = .inl p) (right : s.regs 5 = .inl q) (dest : s.regs 4 = .inl out)
    (live : Protected lhs) (room : out+n ≤ 2^w) (fit : n < 2^w) (hp : p+n ≤ 2^w) (hq : q+n ≤ 2^w)
    (sx : p+n ≤ out ∨ out ≤ p) (sy : q+n ≤ out ∨ out ≤ q)
    (hx : Holds s p x) (hy : Holds s q y) :
    ∃ t, Exec w (diagonal lhs) s t (1 + (n * 10 + 2)) ∧
      Writes w (diagonal lhs) s out n ∧
      Holds t out ((Matrix.diagonal x).mulVec y) ∧ Keep s t ∧ Outside s t out n := by
  have eq : (Matrix.diagonal x).mulVec y = fun i => x i * y i :=
    funext fun i => Matrix.mulVec_diagonal x y i
  rw [eq]
  exact zip_spec multiply head left right dest live
    room fit hp hq sx sy hx hy

theorem scaleAt_spec {src : Reg} {c : ℝ} (head : Bounds s n) (left : s.regs 4 = .inl p)
    (source : s.regs src = .inl q) (live : Protected src) (rate : s.regs 7 = .inr c)
    (fit : n < 2^w) (hp : p+n ≤ 2^w) (hq : q+n ≤ 2^w) (safe : q+n ≤ p ∨ p ≤ q)
    (hx : Holds s q x) :
    ∃ t, Exec w (scaleAt src) s t (1 + (n * 8 + 2)) ∧
      Writes w (scaleAt src) s p n ∧
      Holds t p (c • x) ∧ Keep s t ∧ Outside s t p n := by
  apply update_spec (b := 3) head left fit hp rfl
  intro j d h
  have xl := (h.keep src live).trans source
  have read := exec_loadFieldAt (tmp := 10) (dst := 8) xl h.idx (by omega : q+j.val < 2^w)
    ((h.rest _ (by omega)).trans (hx j))
  have hc := (h.keep 7 (by decide)).trans rate
  refine ⟨_, (read.seq (exec_mul (dst := 8) (a := 7) (b := 8) (x := c) (y := x j)
    (by exact hc) rfl)), rfl, ?_, ?_, rfl⟩
  · exact h.idx
  · intro l hl
    obtain ⟨_, h8, _, h10, _⟩ := protected_ne hl
    simp [Data.set, h8, h10]

theorem scale_spec {c : ℝ} (head : Bounds s n) (left : s.regs 4 = .inl p)
    (rate : s.regs 7 = .inr c) (fit : n < 2^w) (hp : p+n ≤ 2^w) (hx : Holds s p x) :
    ∃ t, Exec w scale s t (1 + (n * 8 + 2)) ∧
      Writes w scale s p n ∧
      Holds t p (c • x) ∧ Keep s t ∧ Outside s t p n :=
  scaleAt_spec head left left (by decide) rate fit hp hp (by omega) hx

end
end MatrixAlgorithms.Kernel
