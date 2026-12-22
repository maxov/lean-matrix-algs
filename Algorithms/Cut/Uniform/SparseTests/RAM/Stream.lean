import Algorithms.Matrix.Sparse.Encoding
import Algorithms.Machine.Memory.Scratch
import Algorithms.Cut.Uniform.SparseTests.Scatter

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

def fetch : Block := .seq (loadAt 9 10 7 3) <| .seq (loadAt 8 10 5 3) (loadAt 8 10 12 8)

theorem fetch_spec (h : Ready a o w s) (i : Fin z) (idx : s.regs 3 = .inl i.val) :
    ∃ t, Exec w fetch s t 6 ∧ t.regs 9 = .inl (a.row i).val ∧
      t.regs 8 = .inr (a.u (a.col i)) := by
  have fit := h.fit
  unfold dest cols rows at fit
  refine ⟨_,thenDo 4 (exec_loadWordAt h.row idx (by unfold rows; omega)
      (by omega) (h.r i)) <|
    thenDo 2 (exec_loadWordAt (a := cols o m z) (i := i.val) (by exact h.col)
      (by exact idx) (by unfold cols rows; omega) (by omega) (h.c i))
      (exec_loadFieldAt (a := o+1+1) (i := (a.col i).val) (by exact h.base)
        rfl (by omega) (h.u _)),rfl,rfl⟩

theorem capacity_spec (h : Ready a o w s) (cur : s.regs 13 = .inl (dest o m z))
    (out : s.regs 4 = .inl (dest o m z)) :
    ∃ t, Exec w (zeroScatter fetch) s t (4*n+z*13+7) ∧
      Holds t (dest o m z) a.cap ∧ Ready a o w t ∧
      (∀ j, j < dest o m z → t.mem j = s.mem j) := by
  have room := h.fit
  obtain ⟨t,run,_,cap,_,fr⟩ := zeroScatter_spec (result := a.cap) (b := z*13) (element := fetch)
    cur h.tests h.one (by omega : dest o m z+n < 2^w) (by
      intro d k mem zero
      have h' : Ready a o w d := h.move (by
        intro j hj ne _
        have p := protected_ne hj
        exact k _ (by simp; tauto)) (fun j hj => mem j (.inl hj))
      apply Kernel.scatter_spec a.row (a.u ∘ a.col) 0 (b := 6) h'.toBounds
        ((k 4 (by decide)).trans out) (by omega) (by omega) zero rfl
      intro i e keep rest idx
      obtain ⟨f,r,row,v⟩ := fetch_spec (h'.move (fun j hj _ _ => keep j hj)
        (fun j hj => rest j (.inl hj))) i idx
      have frame := Frame.scratch r.within {8,9,10} (by decide)
      refine ⟨_,r,row,v,(frame.reg 3 (by decide)).trans idx,?_,frame.mem_eq⟩
      intro j hj
      obtain ⟨_,a,b,c,_⟩ := protected_ne hj
      exact frame.reg j (by simp [a,b,c]))
  have rest := fun j (hj : j < dest o m z) => fr.mem j (by simp; omega)
  refine ⟨_,run,cap,h.move ?_ rest,rest⟩
  intro j hj ne _
  obtain ⟨p,q,r,u,v⟩ := protected_ne hj
  exact fr.reg j (by simp [p,q,r,u,v,ne])

end
end UniformCut.SparseTests.RAM
