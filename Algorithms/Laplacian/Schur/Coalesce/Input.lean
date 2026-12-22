import Algorithms.Laplacian.Schur.Coalesce.Pass
import Algorithms.Matrix.Sparse.Layout

namespace GraphAlgorithms.Coalesce
open MatrixAlgorithms MatrixAlgorithms.Kernel GraphAlgorithms.Elim
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {w n m r c v p q : ℕ} {s t : D} {G : Graph n m}

structure Network where
  n : ℕ
  m : ℕ
  G : Graph n m

/-- Three ordinary length-prefixed arrays followed by the vertex count. -/
def enc : ValueEncoding real Network :=
  (encProd COO.triplesEnc encWord).comap (fun a => (a.G.coords.triples,a.n)) (by
    rintro ⟨n,m,G⟩ ⟨k,l,H⟩ eq
    obtain ⟨h,rfl⟩ := Prod.mk.inj eq
    have size : m = l := by simpa [COO.triples] using congrArg (fun t => t.2.2.length) h
    subst l
    rw [show G = H from Graph.cells_inj (congrArg COO.triplesEnc.encode h)])

def prepare : Block :=
  .seq COO.locate <| .seq (.op (.load 15 14)) <|
  .seq (.op (.alu .wordMul 14 ![15,15])) <|
  .seq (.op (.copy 4 12)) (.op (.copy 13 12))

def gather : Block := .seq prepare (zeroScatter contribution)

structure Total (p n : ℕ) (s : D) : Prop where
  one : s.regs 1 = .inl 1
  start : s.regs 4 = .inl p
  stop : s.regs 13 = .inl (p+n*n)
  size : s.regs 14 = .inl (n*n)
  dim : s.regs 15 = .inl n

theorem gather_spec (zero : s.regs 0 = .inl 0)
    (data : OutputsSlice s.mem 0 (enc.encode ⟨n,m,G⟩))
    (wide : n < 2^w) (fit : COO.width m+n*n < 2^w) :
    ∃ t, Exec w gather s t (14+(4*(n*n)+m*17+7)) ∧
      Total (COO.width m) n t ∧ Holds t (COO.width m) (totals G) ∧
      (∀ i, i < COO.width m → t.mem i = s.mem i) := by
  obtain ⟨cells,dim⟩ := MatrixAlgorithms.split (l := G.cells) (r := [.inl n]) data
  obtain ⟨len,mat⟩ := COO.unpack_arrays (A := G.coords) cells
  simp only [zero_add] at mat
  rw [Graph.cells,COO.triples_length,zero_add,outputsSlice_cons] at dim
  let p := COO.width m
  have low : 1+m ≤ p ∧ COO.columns m+m ≤ p ∧ COO.weights m+m ≤ p ∧ COO.height m < p := by
    unfold p COO.width COO.height COO.weights COO.columns; omega
  obtain ⟨d,load,h,mem⟩ := COO.locate_spec zero len (by omega : COO.width m < 2^w)
  let u := (((d.set 15 (.inl n)).set 14 (.inl (n*n))).set 4 (.inl p)).set 13 (.inl p)
  have init : Exec w prepare s u 14 :=
    thenDo 4 load <| thenDo 3 (exec_read h.h ((congrFun mem _).trans dim.1)
      (by omega) (decide_eq_true wide)) <|
    thenDo 2 (exec_wordMul (i := n) (j := n) rfl rfl wide wide (by omega)) <|
    thenDo 1 (exec_copy (n := p) (by exact h.w) (by omega))
      (exec_copy (n := p) (by exact h.w) (by omega))
  have tab : COO.Arrays u 1 (COO.columns m) (COO.weights m) G.coords :=
    mat.keep (p := p) (len := 0) (fun i _ => congrFun mem i) low.1 low.2.1 low.2.2.1
  have run : ∃ t, Exec w (zeroScatter contribution) u t (4*(n*n)+m*17+7) ∧
      Writes w (zeroScatter contribution) u p (n*n) ∧ Holds t p (totals G) ∧
      t.regs 13 = .inl (p+n*n) ∧ Frame (M := real) {3,8,9,10,11,13} (Set.Ico p (p+n*n)) u t := by
    apply zeroScatter_spec (s := u) rfl rfl h.one fit
    intro y reg out start
    have same := tab.keep out low.1 low.2.1 low.2.2.1
    have eq : totals G = scattered (key G) G.weight 0 := by
      funext i
      simp [totals,scattered,Graph.gather]
    rw [eq]
    refine scatter_spec (b := 10) _ _ _ ⟨(reg 1 (by decide)).trans h.one,
      (reg 2 (by decide)).trans h.len⟩ ((reg 4 (by decide)).trans rfl)
      (by omega) fit.le start rfl ?_
    intro i z keep frame idx
    have kept j hj h' := (keep j hj).trans (reg j h')
    exact contribution_spec (same.keep frame low.1 low.2.1 low.2.2.1)
      ((kept 15 (by decide) (by decide)).trans rfl)
      ((kept 7 (by decide) (by decide)).trans h.row)
      ((kept 5 (by decide) (by decide)).trans h.col)
      ((kept 6 (by decide) (by decide)).trans h.val)
      (by omega) (by omega) (by omega) wide (by omega) i idx
  obtain ⟨t,pass,_,sums,last,f⟩ := run
  exact ⟨_,init.seq pass,⟨(f.reg 1 (by decide)).trans h.one,(f.reg 4 (by decide)).trans rfl,
    last,(f.reg 14 (by decide)).trans rfl,(f.reg 15 (by decide)).trans rfl⟩,sums,
    fun i hi => (f.mem i (by simp [Set.mem_Ico,p]; omega)).trans (congrFun mem i)⟩

end
end GraphAlgorithms.Coalesce
