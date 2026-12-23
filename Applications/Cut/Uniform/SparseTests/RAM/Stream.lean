import Algorithms.Matrix.Sparse.Encoding
import Algorithms.Matrix.Indexed.Reduce
import Applications.Cut.Uniform.SparseTests.Scatter

/-! Read a sparse test stream in its original order, with the edge tests
first in the numbering. The coefficients are computed from raw capacities. -/
namespace UniformCut.SparseTests.RAM
open MatrixAlgorithms MatrixAlgorithms.Kernel Matrix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n m z w o : ℕ} {s t : D}

/-- n tests, m edges and z memberships. -/
structure Stream (n m z : ℕ) where
  row : Fin z → Fin n
  col : Fin z → Fin m
  u : Vec m

namespace Stream
variable (a : Stream n m z)

def cap := scattered a.row (a.u ∘ a.col) 0

def tests : COO n m z := ⟨a.row,a.col,fun j =>
  if (a.row j).val < m then 1 else a.u (a.col j) / a.cap (a.row j)⟩

def raw : Cells := .inl n :: (vectorEnc.encode (List.ofFn a.u) ++
  (indexEnc.encode (indices a.row) ++ indexEnc.encode (indices a.col)))

end Stream

def rows (o m : ℕ) := o+1+1+m+1
def cols (o m z : ℕ) := rows o m + z + 1
def dest (o m z : ℕ) := cols o m z + z

structure Ready (a : Stream n m z) (o w : ℕ) (s : D) : Prop extends Bounds s z where
  row : s.regs 7 = .inl (rows o m)
  col : s.regs 5 = .inl (cols o m z)
  base : s.regs 12 = .inl (o+1+1)
  edges : s.regs 15 = .inl m
  tests : s.regs 14 = .inl n
  addr : s.regs 16 = .inl (dest o m z)
  value : s.regs 6 = .inl (dest o m z + n)
  r : Indices s (rows o m) a.row
  c : Indices s (cols o m z) a.col
  u : Holds s (o+1+1) a.u
  fit : dest o m z + n + z < 2^w

variable {a : Stream n m z}

theorem Ready.move (h : Ready a o w s)
    (keep : ∀ i : Reg, Protected i → i ≠ 13 → i ≠ 4 → t.regs i = s.regs i)
    (rest : ∀ j, j < dest o m z → t.mem j = s.mem j) : Ready a o w t :=
  ⟨⟨(keep 1 (by decide) (by decide) (by decide)).trans h.one,
    (keep 2 (by decide) (by decide) (by decide)).trans h.len⟩,
    (keep 7 (by decide) (by decide) (by decide)).trans h.row,
    (keep 5 (by decide) (by decide) (by decide)).trans h.col,
    (keep 12 (by decide) (by decide) (by decide)).trans h.base,
    (keep 15 (by decide) (by decide) (by decide)).trans h.edges,
    (keep 14 (by decide) (by decide) (by decide)).trans h.tests,
    (keep 16 (by decide) (by decide) (by decide)).trans h.addr,
    (keep 6 (by decide) (by decide) (by decide)).trans h.value,
    fun i => (rest _ (by unfold dest cols; omega)).trans (h.r i),
    fun i => (rest _ (by unfold dest; omega)).trans (h.c i),
    fun i => (rest _ (by unfold dest cols rows; omega)).trans (h.u i),h.fit⟩

abbrev fetch := gatherEntry

theorem fetch_spec (h : Ready a o w s) (i : Fin z) (idx : s.regs 3 = .inl i.val) :
    ∃ t, Exec w fetch s t 6 ∧ t.regs 9 = .inl (a.row i).val ∧
      t.regs 8 = .inr (a.u (a.col i)) := by
  have fit := h.fit
  unfold dest cols rows at fit
  exact gatherEntry_spec i idx h.row h.col h.base (by unfold rows; omega)
    (by unfold cols rows; omega) (by omega) (by omega) h.r h.c h.u

theorem capacity_spec (h : Ready a o w s) (cur : s.regs 13 = .inl (dest o m z))
    (out : s.regs 4 = .inl (dest o m z)) :
    ∃ t, Exec w (zeroScatter fetch) s t (4*n+z*13+7) ∧
      Holds t (dest o m z) a.cap ∧ Ready a o w t ∧
      (∀ j, j < dest o m z → t.mem j = s.mem j) := by
  have room := h.fit
  have lanes : rows o m + z ≤ dest o m z := by unfold dest cols; omega
  have lanes' : o+1+1+m ≤ dest o m z := by unfold dest cols rows; omega
  have last : cols o m z + z = dest o m z := rfl
  obtain ⟨t,run,_,cap,_,fr⟩ := gatherSum_spec (w := w) (m := m) h.toBounds out cur h.tests h.row h.col h.base
    (by omega) (by omega) (by omega) (by omega) (by omega) (.inl lanes)
    (.inl last.le) (.inl lanes') h.r h.c h.u
  have rest := fun j (hj : j < dest o m z) => fr.mem j (by simp; omega)
  refine ⟨_,run,cap,h.move ?_ rest,rest⟩
  intro j hj ne _
  obtain ⟨p,q,r,u,v⟩ := protected_ne hj
  exact fr.reg j (by simp [p,q,r,u,v,ne])

end
end UniformCut.SparseTests.RAM
