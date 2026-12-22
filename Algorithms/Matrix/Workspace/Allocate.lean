import Algorithms.Matrix.Workspace.Band
import Algorithms.Matrix.Workspace.Allocation

/-! Execute fractional selection. Use the scratch page first as a tournament, then as the output. Slots 56 to 58 store the price and the two masses. The fraction replaces the lower mass. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

variable {v : ℝ}

structure Book (w a : ℕ) (p q r : Slot) (i j k : Page) (x y : Vec n) (v : ℝ)
    (s : Machine) : Prop where
  ready : Ready w a s
  len : get s p = .inl n
  budget : get s q = .inr v
  zero : get s r = .inr 0
  keys : Stored a s i x
  mass : Stored a s j y
  indices : p < 56 ∧ q < 56 ∧ r < 56
  left : i < k
  right : j < k

theorem Book.keep {z : Slot} (h : Book w a p q r i j k x y v s) (e : Before a s t k)
    (le : 56 ≤ z) (c : ℝ) : Book w a p q r i j k x y v (put t z c) := by
  have reg (l : Slot) (lt : l < 56) : get (put t z c) l = get s l :=
    (get_other _ _ (lt.trans_le le).ne).trans (congrFun e.regs _)
  exact ⟨(e.ready h.ready).put_field (by change 56 ≤ z.val at le; omega) _,
    (reg _ h.indices.1).trans h.len,(reg _ h.indices.2.1).trans h.budget,
    (reg _ h.indices.2.2).trans h.zero,(e.vector h.keys h.left).put_field _ _,
    (e.vector h.mass h.right).put_field _ _,h.indices,h.left,h.right⟩

def weigh (p q r : Slot) (i j k : Page) : Program :=
  .seq (threshold p q r i j k 56) <| .seq (reducePairs p 56 r j i lowerMass 57)
    (reducePairs p 56 r j i upperMass 58)

def weighTime (n : ℕ) :=
  let scan := 6+(1+(1+(n*(4+4+4)+2)))+1
  (9+Tournament.priceTime n+1)+(scan+scan)

theorem Book.weigh (h : Book w a p q r i j k x y v s) (pos : 0 < v) (nn : ∀ l, 0 ≤ y l)
    (size : 4*n+1 ≤ a) :
    let c := Tournament.price x y v
    ∃ t, ExecWithin w (Workspace.weigh p q r i j k) s t (weighTime n) ∧
      Book w a p q r i j k x y v t ∧ get t 56 = .inr c ∧ get t 57 = .inr (lower x y c) ∧
      get t 58 = .inr (upper x y c) ∧ Band a s t 56 58 k := by
  intro c
  obtain ⟨u,sort,fr⟩ := threshold_spec h.ready h.len h.budget h.zero h.keys h.mass
    pos nn h.left h.right size 56
  have e := fr.before le_rfl
  have h₁ := h.keep e le_rfl c
  obtain ⟨t,small,regs,mem⟩ := reducePairs_spec (lowerMass_spec c) h₁.ready h₁.len
    h₁.mass h₁.keys (get_put u 56 c) h₁.zero 57
  have l := unchanged (a := a) regs mem k
  have h₂ := h₁.keep (z := 57) l (by decide) (lower x y c)
  have price : get (put t 57 (lower x y c)) 56 = .inr c := by rw [get_other _ _ (by decide),regs,get_put]
  obtain ⟨z,big,g,m⟩ := reducePairs_spec (upperMass_spec c) h₂.ready h₂.len h₂.mass h₂.keys
    price h₂.zero 58
  have d := unchanged (a := a) g m k
  have frame := ((e.band 56 58).set le_rfl (by decide) c).trans
    ((l.band 56 58).set (by decide : (56:Slot) ≤ 57) (by decide) (lower x y c))
  exact ⟨_,sort.seq (small.seq big),h₂.keep d (by decide) _,
    (get_other _ _ (by decide)).trans ((congrFun g _).trans price),
    (get_other _ _ (by decide)).trans ((congrFun g _).trans (get_put ..)),get_put ..,
    frame.trans ((d.band 56 58).set (by decide) le_rfl _)⟩

def allocate (p q r : Slot) (i j k : Page) : Program :=
  .seq (weigh p q r i j k) <| .seq (tieRate q 57 58 57) (zip p 56 57 i i k applyFraction)

def allocationTime (n : ℕ) := weighTime n + (8+(10+n*(6+9)))

theorem allocate_spec (h : Book w a p q r i j k x y v s) (pos : 0 < v) (nn : ∀ l, 0 ≤ y l)
    (size : 4*n+1 ≤ a) (le : lower x y (Tournament.price x y v) ≤ v) :
    ∃ t, ExecWithin w (allocate p q r i j k) s t (allocationTime n) ∧ Ready w a t ∧
      get t 56 = .inr (Tournament.price x y v) ∧ Stored a t k (shares x y v) ∧
      Band a s t 56 58 k := by
  let c := Tournament.price x y v
  let f := fraction v (lower x y c) (upper x y c)
  obtain ⟨u,run,book,price,small,big,frame⟩ := h.weigh pos nn size
  obtain ⟨t,div,regs,mem⟩ := tieRate_spec book.ready book.budget small big le 57
  have d := unchanged (a := a) regs mem k
  have g := book.keep (z := 57) d (by decide) f
  have atPrice : get (put t 57 f) 56 = .inr c := by rw [get_other _ _ (by decide),regs,price]
  obtain ⟨z,last,out,e⟩ := zip_spec (k := k) (v := shares x y v) (applyFraction_spec c f)
    g.ready g.len g.keys g.keys atPrice (get_put ..) rfl
  exact ⟨z,run.seq (div.seq last),e.ready g.ready,(congrFun e.regs _).trans atPrice,out,
    (frame.trans ((d.band 56 58).set (by decide) (by decide) f)).write e le_rfl⟩

end
end MatrixAlgorithms.Workspace
