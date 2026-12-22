import Algorithms.Laplacian.Factor.Storage.Setup.Init

/-! Incidence rows for an ordinary graph. This shares the paid replication,
zero-weight test, and loop suppression with the grounded builder. -/
namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {w n m r a c v p B : ℕ} {s t : D} {G : Graph n m}

def readEdge : Block :=
  .seq (loadAt 8 11 7 3) <| .seq (loadAt 9 11 5 3) <| .seq (loadAt 10 11 6 3)
    (.op (.alu .div 10 ![10,17]))

def buildRows : Block := .seq clear (populateFrom readEdge)

theorem buildRows_spec (ptr : Pointers n B (p+n) s) (base : s.regs 4 = .inl p)
    (len : s.regs 2 = .inl m) (left : s.regs 7 = .inl a)
    (right : s.regs 5 = .inl c) (wt : s.regs 6 = .inl v)
    (num : s.regs 16 = .inl r) (scale : s.regs 17 = .inr (r : ℝ))
    (zero : s.regs 18 = .inr 0) (mat : COO.Arrays s a c v G.coords)
    (ha : a+m ≤ p) (hc : c+m ≤ p) (hv : v+m ≤ p) (hr : 0 < r)
    (cap : m*r ≤ B) (fit : stop (p+n) n B < 2^w) :
    ∃ t, ExecWithin w buildRows s t (9+12*n+m*(14+27*r)) ∧
      Rows B (p+n) (Elim.split G r hr) t ∧ Marked (N := n) ∅ p t ∧
      (∀ j, j < p → t.mem j = s.mem j) := by
  have space : p+n+n < 2^w := by unfold stop values ids at fit; omega
  obtain ⟨u,run,flags,empty,regs,mem⟩ := clearAt_spec (B := B) ⟨ptr.one,len⟩ ptr.dim
    base (by omega : m < 2^w) space
  have hu : Pointers n B (p+n) u := by
    obtain ⟨one,lens,lab,val,dim⟩ := ptr
    constructor <;> rwa [regs _ (by decide)]
  have get (i : Fin m) (d : D) (idx : d.regs 3 = .inl i.val)
      (keep : ∀ j, Retain j → d.regs j = u.regs j)
      (out : Outside u d (p+n) (stop (p+n) n B-(p+n))) :
      ∃ y, ExecWithin w readEdge d y 7 ∧ y.regs 8 = .inl (G.src i).val ∧
        y.regs 9 = .inl (G.dst i).val ∧ y.regs 10 = .inr (G.weight i / r) := by
    have same j hj := (keep j hj).trans (regs j hj)
    have tab := (mat.keep mem ha hc hv).keep out (by omega) (by omega) (by omega)
    refine ⟨_,(thenDo 5 (exec_loadWordAt ((same 7 (by decide)).trans left) idx (by omega)
      ((G.src i).isLt.trans (by omega)) (tab.row i)) <|
      thenDo 3 (exec_loadWordAt (a := c) (i := i.val) (by exact (same 5 (by decide)).trans right)
        (by exact idx) (by omega) ((G.dst i).isLt.trans (by omega)) (tab.col i)) <|
      thenDo 1 (exec_loadFieldAt (a := v) (i := i.val) (by exact (same 6 (by decide)).trans wt)
        (by exact idx) (by omega) (tab.weight i))
        (exec_div (x := G.weight i) (y := (r:ℝ)) rfl
          (by exact (same 17 (by decide)).trans scale) (by positivity))).within,rfl,rfl,rfl⟩
  obtain ⟨t,scan,rows,_,mt⟩ := populateFrom_spec (A := G) (readEdge := readEdge) (b := 7) hu
    ((regs 2 (by decide)).trans len) ((regs 18 (by decide)).trans zero)
    ((regs 16 (by decide)).trans num) hr empty cap fit (by omega) (by decide) get
  exact ⟨_,(run.within.seq scan).mono (le_of_eq (by ring)),rows,fun i => (mt _ (by omega)).trans (flags i),
    fun j hj => (mt _ (by omega)).trans (mem _ (.inl hj))⟩

end
end GraphAlgorithms.Elim.Incidence.Machine
