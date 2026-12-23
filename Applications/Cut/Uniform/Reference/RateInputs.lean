import Applications.Cut.Uniform.Reference.Physical
import Applications.Cut.Uniform.Solver.Assembly.Preserve

/-! Continue from the physical pricing exit. The three rate arrays
occupy the first free addresses above the entire pricing region. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open GraphAlgorithms MatrixAlgorithms RAMLib RAMLib.Registers RAMLib.Online.Flat
open RAMLib.Algebraic SparseTests Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m k q w p : ℕ} {y z : Exit 25} {b : Board n m (Fin q) (Fin k)}
local notation "U" => p+n+COO.width m
local notation "A" => Pricing.upper n m k (U)

def rateBase (n m k p : ℕ) := Pricing.upper n m k (p+n+COO.width m)

def prepare (n m k p : ℕ) :=
  rename (localReg 1) <| Assembly.preserve n m 1 (COO.columns m) (p+n+COO.width m) (rateBase n m k p)

structure Ready (p w : ℕ) (y : Exit 25) (b : Board n m (Fin q) (Fin k))
    : Prop extends Live p w y b where
  ne : b.is ≠ []
  space : Owners.ceiling n m k ≤ p
  room : rateBase n m k p + m + m + n < 2^w
  arrays : Assembly.Output b (b.startState ne) (rateBase n m k p) (view (localReg 1) y.2)

theorem Live.keep (h : Live p w y b) (space : Owners.ceiling n m k ≤ p)
    (ret : z.1 = z.2.regs 8)
    (fr : Assembly.Preserved (view (localReg 1) y.2) (view (localReg 1) z.2) (A)) :
    Live p w z b := by
  have small := count_le b h.tests h.levels
  obtain ⟨ne,key,val⟩ := h.result.selected
  change 0 < q at ne
  have gap := (Owners.reserve n m k (Nat.pos_of_mul_pos_right (ne.trans_le small))).trans space
  have top : (U)+m+(m+q) ≤ A := by have pow := Nat.two_pow_pos (Pricing.privateBits n m k); unfold Pricing.upper Pricing.arena; omega
  refine ⟨h.tests,h.levels,⟨h.result.packed.keep fr.tests fr.coord ?_,
    ⟨ne,fr.index.trans key,fr.score.trans val⟩,?_,?_,?_⟩,?_,ret,?_,?_,?_⟩
  · intro j hj
    change j < Owners.limit n m k at hj
    exact fr.low j (by omega)
  · intro i
    have hi : i.val < m+q := i.isLt
    exact (fr.low ((U)+m+i.val) (by omega)).trans (h.result.weights i)
  · exact fun j hj => h.result.region j (fr.price.symm.trans hj)
  · obtain ⟨v,ptr,fit,endAt,stored,valid⟩ := h.result.quoted
    have bound : v+1+m ≤ A := (h.result.region _ ptr).2
    refine ⟨_,fr.price.trans ptr,fit,endAt,Record.keepSlice stored ?_,valid⟩
    intro j _ hj
    rw [vector_length] at hj
    change j < v+(m+1) at hj
    exact fr.low _ (by omega)
  · intro i hi j
    have hj : j.val < n := j.isLt
    exact (fr.low (Owners.limit n m k+j.val) (by omega)).trans
      (h.incumbent i (fr.index.symm.trans hi) j)
  · exact fun i => (fr.low (p+i.val) (by omega)).trans (h.fallback i)
  · apply Record.keepSlice h.original
    intro j _ hj
    change j < p+n+(b.G.cells ++ [Sum.inl (β := ℝ) n]).length at hj
    rw [List.length_append,GraphAlgorithms.Graph.cells,COO.triples_length] at hj
    change j < p+n+COO.width m at hj
    exact fr.low _ (by omega)
  · exact fun i => (fr.low ((U)+i.val) (by omega)).trans (h.clipped i)

theorem Live.prepare (h : Live p w y b) (space : Owners.ceiling n m k ≤ p)
    (room : (A)+m+m+n < 2^w) :
    ∃ z : Exit 25, ExecWithin w (Board.prepare n m k p) y.2 z.2 (Assembly.time n m+4) ∧
      z.1 = y.1 ∧ Ready p w z b := by
  obtain ⟨pos,_,_⟩ := h.result.selected
  change 0 < q at pos
  have ne : b.is ≠ [] := by rw [h.tests]; simpa using pos.ne'
  obtain ⟨v,ptr,_,_,stored,_⟩ := h.prices ne
  have last : v+1+m ≤ A := (h.result.region _ ptr).2
  have small := count_le b h.tests h.levels
  have high : (U)+m+(m+q) ≤ A := by have pow := Nat.two_pow_pos (Pricing.privateBits n m k); unfold Pricing.upper Pricing.arena; omega
  have ret := h.ret.symm.trans (h.first ne)
  have fit := (firstTest b ne).isLt
  have head : COO.columns m+m ≤ COO.width m := by unfold COO.width COO.height COO.weights; omega
  obtain ⟨t,go,out,fr⟩ := Assembly.preserve_spec (s := view (localReg 1) y.2)
    (b := b) (state := b.startState ne) (u := (U)) (r := 1) (c := COO.columns m)
    (j := (firstTest b ne).val) h.result.packed.table.row h.result.packed.table.col
    h.clipped ptr (vector_slice.mp stored).2 (h.first_pair ne).2 ret
    (by omega) (by unfold COO.columns at head; omega) (by omega) last (by omega) room
  obtain ⟨d,run,eq,_⟩ := invokeWithin (x := y.2) (Nat.le_add_right 24 1) go
  subst t
  exact ⟨(d.regs 8,d),run,fr.index.trans h.ret.symm,h.keep space rfl fr,ne,space,room,out⟩

end UniformCut.RAM.Numerical.Board

namespace UniformCut.RAM.Hierarchy
open GraphAlgorithms RAMLib.Online.Flat Cslib.GenericRAM
variable {n m w p : ℕ} {G : GraphAlgorithms.Graph n m} {H : Congestion.Network (Fin n) (Fin m)}
    {edges : ∀ e, G.src e ≠ G.dst e} {hn : 2 ≤ n}
    {conn : Network.Connected (List.finRange m) G.src G.dst}
    {t : ℝ} {F : Sides.Side ℝ (List.finRange n)}
    {cert : Clipping.Certificate (List.finRange n) (List.finRange m) G.src G.dst G.weight t F}
    {ps : List (Fin n → Fin n)} {loss : ℝ} {y : Exit 25}
local notation "N" => Fintype.card (Fin n)
local notation "M" => Fintype.card (Fin m)

theorem ready (out : Packed G H w t p ps y) (safe : bufferEnd H ≤ p)
    (room : Numerical.Board.rateBase N M (H.autoBits+1) p + M + M + N < 2^w)
    (h : NumericalLayout G edges hn conn cert ps loss (Numerical.Board.Live p w y)) :
    ∃ z : Exit 25, ExecWithin w (Numerical.Board.prepare N M (H.autoBits+1) p) y.2 z.2
      (Assembly.time N M+4) ∧ z.1 = y.1 ∧ z.1 = z.2.regs 8 ∧
      NumericalLayout G edges hn conn cert ps loss (Numerical.Board.Ready p w z) := by
  have space : SparseTests.Owners.ceiling N M ps.length ≤ p := by
    rw [out.1]
    exact (le_max_right ..).trans ((Nat.le_add_right ..).trans safe)
  rw [← out.1] at room ⊢
  obtain ⟨cost,cap,solver,probe,lay,lo,good,live⟩ := h
  obtain ⟨z,go,key,hz⟩ := live.prepare space room
  exact ⟨_,go,key,hz.ret,cost,cap,solver,probe,lay,lo,good,hz⟩

end UniformCut.RAM.Hierarchy
