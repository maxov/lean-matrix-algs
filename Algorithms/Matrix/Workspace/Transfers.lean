import Algorithms.Matrix.Indexed.Transfers
import Algorithms.Matrix.Sparse.Theory.Groups
import Algorithms.Matrix.Workspace.Batch

/-! Transport indexed balances into a second vector on stored pages. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

open Indexed.Transfers
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {xs : List (Move V E)} {f : E → ℝ} {d : V → ℝ} {c : ℝ}

def transfer (p q : Slot) (i j k : Page) : Workspace.Program :=
  invokeWith [(5,slot i),(6,slot j),(15,p),(7,slot k),(1,33),(12,q)] batch

omit [DecidableEq V] [DecidableEq E] in
theorem Stored.at_index {l : D} (h : Stored a s i (COO.flatten d)) (mem : l.mem = s.mem) :
    At l (base a i) d := by
  intro v
  rw [mem]
  simpa only [loc,COO.flatten_at] using h.data (Fintype.equivFin V v)

omit [DecidableEq V] [DecidableEq E] in
theorem of_at_index {l : D} (h : At l (base a i) d) (size : Fintype.card V < a)
    (mem : l.mem = s.mem) : Stored a s i (COO.flatten d) := by
  refine ⟨size,?_⟩
  intro j
  obtain ⟨v,rfl⟩ := (Fintype.equivFin V).surjective j
  rw [COO.flatten_at,← mem]
  exact h v

theorem transfer_spec (h : Ready w a s) (rate : get s p = .inr c)
    (len : get s q = .inl (base a k+(cells xs).length))
    (src : Stored a s i (COO.flatten d)) (out : Stored a s j (COO.flatten f))
    (inp : Packed a s k (cells xs)) (ij : i < j) (jk : j < k) :
    ∃ t, ExecWithin w (transfer p q i j k) s t (6+(xs.length*24+2)) ∧
      Stored a t i (COO.flatten (result c f d xs).2) ∧ Stored a t j (COO.flatten (result c f d xs).1) ∧
      Before a s t i := by
  have := h.room k
  have := inp.size
  have := src.size
  have := out.size
  have := apart a ij
  have := apart a jk
  let P (t : D) := At t (base a i) (result c f d xs).2 ∧ At t (base a j) (result c f d xs).1 ∧
    ∀ l, l < base a i ∨ base a j+Fintype.card E ≤ l → t.mem l = s.mem l
  obtain ⟨t,run,regs,v,u,mem⟩ := invokeWith_spec (r := 24) (P := P) (body := batch)
    (cost := xs.length*24+2) (args := [(5,slot i),(6,slot j),(15,p),(7,slot k),(1,33),(12,q)])
    h.valid (by simp only [List.map_cons,List.map_nil]; decide)
    (by
      intro l same setup
      simp only [List.map_cons,List.map_nil,List.cons.injEq] at setup
      obtain ⟨bal,dest,coeff,ptr,one,stop,_⟩ := setup
      obtain ⟨t,ex,v,u,fr⟩ := batch_spec (p := base a i) (q := base a j)
        (r := base a k) (xs := xs) (d := d) (f := f)
        (by omega) (by omega) (by omega : base a k+(cells xs).length < 2^w)
        (bal.trans (h.ptr i)) (dest.trans (h.ptr j)) (coeff.trans rate) (ptr.trans (h.ptr k)) (one.trans h.one) (stop.trans len) (by rw [same]; exact inp.data)
        (src.at_index same) (out.at_index same)
      exact ⟨_,ex,v,u,fun j hj => (fr j hj).trans (congrFun same j)⟩)
  have endAt : base a k+a ≤ 64+32*a := by
    rw [base,Nat.add_assoc,← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ k.isLt) _
  exact ⟨t,run,of_at_index v src.size rfl,of_at_index u out.size rfl,regs,
    fun l lo => mem l (.inl lo),fun l hi => mem l (by omega)⟩

end
end MatrixAlgorithms.Workspace
