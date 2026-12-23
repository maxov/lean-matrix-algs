import Applications.Cut.Uniform.SparseTests.Pricing.Private
import Algorithms.Matrix.Vector.Cells

/-! Construct the private pricing request from three disjoint sources.
Lengths are read from live registers, including the packed entry count. -/
noncomputable section
namespace UniformCut.SparseTests.Pricing
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m z p r c lo hi w : ℕ} {a : Stream n m z} {x : Vec n} {s : D}

def coords (a : Stream n m z) :=
  indexEnc.encode (indices a.row) ++ indexEnc.encode (indices a.col)

@[simp] theorem coord_length (a : Stream n m z) : (coords a).length = z+1+(z+1) := by
  rw [coords,List.length_append,index_length,index_length]

def request (a : Stream n m z) (x : Vec n) := vectorEnc.encode (List.ofFn x) ++ a.raw

theorem request_length (a : Stream n m z) (x : Vec n) :
    (request a x).length = n+1+(m+2+(z+1+(z+1))) := by
  rw [request,Stream.raw,List.length_append,vector_length,List.length_cons,List.length_append,
    vector_length,List.length_append,index_length,index_length]
  omega

structure Sources (p r c : ℕ) (a : Stream n m z) (x : Vec n) (s : D) : Prop where
  weights : Holds s p x
  caps : Holds s r a.u
  pairs : OutputsSlice s.mem c (coords a)

structure Loaded (p r c : ℕ) (a : Stream n m z) (x : Vec n) (s : D) : Prop
    extends Sources p r c a x s where
  one : s.regs 1 = .inl 1
  tests : s.regs 2 = .inl n
  edges : s.regs 6 = .inl m
  size : s.regs 7 = .inl (coords a).length
  capacity : s.regs 12 = .inl r
  base : s.regs 13 = .inl p
  packed : s.regs 18 = .inl c

structure Before (p r c lo n m z : ℕ) : Prop where
  weights : p+n ≤ lo
  caps : r+m ≤ lo
  pairs : c+(z+1+(z+1)) ≤ lo

theorem Sources.keep {t : D} (h : Sources p r c a x s) (safe : Before p r c lo n m z)
    (rest : ∀ j, j < lo → t.mem j = s.mem j) : Sources p r c a x t := by
  obtain ⟨first,second,third⟩ := safe
  exact ⟨fun i => (rest _ (by omega)).trans (h.weights i),
    fun i => (rest _ (by omega)).trans (h.caps i),
    Record.keepSlice h.pairs (fun j _ hj => rest j (by rw [coord_length] at hj; omega))⟩

def copy (len : Reg) : Tabulate 24 := ⟨3,len,1,4,9,10,by decide,by decide⟩

def write : Block :=
  .seq (Record.emit 4 1 [2]) <| .seq (Record.appendArray (copy 2) 13) <|
  .seq (Record.emit 4 1 [2,6]) <| .seq (Record.appendArray (copy 6) 12)
    (Record.appendArray (copy 7) 18)

private abbrev fixed (j : Reg) := j ≠ 3 ∧ j ≠ 10 ∧ j ≠ 9

theorem writer (safe : Before p r c lo n m z) (space : lo ≤ hi) (wide : hi < 2^w)
    (valid : Record.Valid w (coords a)) :
    Record.Writer w 4 lo hi (Loaded p r c a x) write (request a x)
      (7*n+7*m+14*z+32) := by
  have stable (d t : D) (h : Loaded p r c a x d)
      (k : ∀ i, fixed i → i ≠ 4 → t.regs i = d.regs i)
      (fr : ∀ j, j < lo ∨ hi ≤ j → t.mem j = d.mem j) : Loaded p r c a x t :=
    ⟨h.toSources.keep safe (fun j hj => fr j (.inl hj)),
      (k 1 (by decide) (by decide)).trans h.one,(k 2 (by decide) (by decide)).trans h.tests,
      (k 6 (by decide) (by decide)).trans h.edges,(k 7 (by decide) (by decide)).trans h.size,
      (k 12 (by decide) (by decide)).trans h.capacity,(k 13 (by decide) (by decide)).trans h.base,
      (k 18 (by decide) (by decide)).trans h.packed⟩
  have scalar := fun (d t : D) (h : Loaded p r c a x d)
      (k : ∀ i, i ≠ 4 → t.regs i = d.regs i) => stable d t h (fun i _ => k i)
  obtain ⟨hp,hr,hc⟩ := safe
  have xok : p+(fieldCells x).length ≤ lo := by rwa [fieldCells_length]
  have uok : r+(fieldCells a.u).length ≤ lo := by rwa [fieldCells_length]
  have cok : c+(coords a).length ≤ lo := by rw [coord_length]; exact hc
  have hd := Record.Writer.emit (I := Loaded p r c a x) (one := 1) (ptr := 4)
    (is := [2]) (xs := [.inl n]) wide (by decide) (by decide)
    (fun s h => ⟨h.one,by simp [h.tests]⟩)
    (by intro v hv; simp at hv; subst v; exact decide_eq_true (by omega : n < 2^w)) scalar
  have mid := Record.Writer.emit (I := Loaded p r c a x) (one := 1) (ptr := 4)
    (is := [2,6]) (xs := [.inl n,.inl m]) wide (by decide) (by decide)
    (fun s h => ⟨h.one,by simp [h.tests,h.edges]⟩)
    (by
      intro v hv
      simp at hv
      rcases hv with rfl|rfl
      · exact decide_eq_true (by omega : n < 2^w)
      · exact decide_eq_true (by omega : m < 2^w)) scalar
  have wx := Record.Writer.copy (I := Loaded p r c a x) (src := 13) (copy 2) fixed
    (fun _ h => h) (by decide) (by decide) (by decide) wide (.inl xok) (by omega)
    (fun _ h => ⟨h.one,by rw [fieldCells_length]; exact h.tests,h.base,h.weights.cells⟩)
    (fieldCells_valid _ _) stable
  have wu := Record.Writer.copy (I := Loaded p r c a x) (src := 12) (copy 6) fixed
    (fun _ h => h) (by decide) (by decide) (by decide) wide (.inl uok) (by omega)
    (fun _ h => ⟨h.one,by rw [fieldCells_length]; exact h.edges,h.capacity,h.caps.cells⟩)
    (fieldCells_valid _ _) stable
  have wc := Record.Writer.copy (I := Loaded p r c a x) (src := 18) (copy 7) fixed
    (fun _ h => h) (by decide) (by decide) (by decide) wide (.inl cok) (by omega)
    (fun _ h => ⟨h.one,h.size,h.packed,h.pairs⟩) valid stable
  have all := hd.seq (wx.seq (mid.seq (wu.seq wc)))
  rw [fieldCells_length,fieldCells_length,coord_length] at all
  simp only [List.length_cons,List.length_nil] at all
  rw [show 7*n+7*m+14*z+32 = 2*1+(7*n+4+(2*2+(7*m+4+(7*(z+1+(z+1))+4)))) by omega]
  rw [request,Stream.raw,vector_cells,vector_cells]
  exact all

end UniformCut.SparseTests.Pricing
