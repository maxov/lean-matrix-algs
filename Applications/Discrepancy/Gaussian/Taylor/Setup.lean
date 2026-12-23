import Applications.Discrepancy.Gaussian.Taylor.Call

/-! Negate the two original component arrays in place. Evaluating
the cached test at zero then decides positive semidefiniteness. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Translate
open MatrixDiscrepancy.Gaussian.Exact.Translation
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q i j k : ℕ} {s a t : X} {A : Table n}
    {x : ℚ} {v : Vector G m} {c : Fin m}

def slots : Tabulate 48 := ⟨3,2,1,4,8,10,by decide,by decide⟩

def neg : Prog := .seq (loadAt 8 10 4 3) (.op (.alu .neg 8 ![8]))

def negTime (m : ℕ) := 1+(m*(3+3+2)+2)

theorem neg_spec {v : Fin m → ℚ} (ptr : s.regs 4 = .inl p) (one : s.regs 1 = .inl 1)
    (len : s.regs 2 = .inl m) (h : ArrayAt s w p v) :
    ∃ t, Exec w (slots.program neg) s t (negTime m) ∧ ArrayAt t w p (-v) ∧
      (∀ i : Fin 48, i ≠ 3 → i ≠ 8 → i ≠ 10 → t.regs i = s.regs i) ∧ UnchangedOutside s t p m := by
  let P := fun i : Fin 48 => i ≠ 3 ∧ i ≠ 8 ∧ i ≠ 10
  have fit := h.fit
  obtain ⟨t,go,_,out,k,r⟩ := slots.spec P (b := 3) (element := neg)
    (z := fun i => .inr (-v i)) (fun _ a => ⟨a.1,a.2.2⟩) (by decide)
    (fun _ => rfl) one len ptr (by omega : m < 2^w) fit.le rfl (by
      intro j a g
      have read := exec_loadFieldAt (w := w) (dst := 8) (tmp := 10)
        ((g.keep 4 (by decide)).trans ptr) g.idx (by omega)
        ((g.rest _ (Or.inr le_rfl)).trans (h.cell j))
      have aux : ∃ b, Exec w neg a b 3 ∧ b.regs 8 = .inr (-v j) :=
        ⟨_,thenDo 1 read (exec_neg (x := v j) rfl),rfl⟩
      obtain ⟨b,run,val⟩ := aux
      have f := Frame.scratch run.within {8,10} (by decide)
      exact ⟨_,run,val,(f.reg 3 (by decide)).trans g.idx,
        fun i hi => f.reg i (by simp [hi.2.1,hi.2.2]),f.mem_eq⟩)
  exact ⟨_,go,⟨fit,out⟩,fun i a b c => k i ⟨a,b,c⟩,r⟩

open MatrixAlgorithms.Dense (flat)

theorem restore (head : s.mem 0 = .inl n) (re : s.mem 1 = .inl (n*n))
    (im : s.mem (2+n*n) = .inl (n*n)) (mat : Stored s w 2 (imag n) A) :
    OutputsSlice s.mem 0 (input.encode ⟨n,A⟩) := by
  change OutputsSlice s.mem 0 (.inl n :: (Rational.vector.encode (List.ofFn (flat (A.map Prod.fst))) ++
    Rational.vector.encode (List.ofFn (flat (A.map Prod.snd)))))
  rw [outputsSlice_cons]
  refine ⟨head,joinSlices (vectorSlice.mpr ⟨re,mat.re.cell⟩) ?_⟩
  rw [vectorCells,List.length_cons,List.length_ofFn,show 0+1+(n*n+1) = 2+n*n by omega]
  exact vectorSlice.mpr ⟨im,mat.im.cell⟩

def flip : Prog := .seq setup <| .seq (.op (.alu .wordMul 2 ![2,2])) <|
  .seq (slots.program neg) <| .seq (.op (.copy 4 5)) (slots.program neg)
def flipCost (n : ℕ) := 8+(1+(negTime (n*n)+(1+negTime (n*n))))

theorem flip_spec (zero : s.regs 0 = .inl 0) (cells : OutputsSlice s.mem 0 (input.encode ⟨n,A⟩))
    (fit : last n < 2^w) :
    ∃ t, Exec w flip s t (flipCost n) ∧ t.regs 0 = .inl 0 ∧
      OutputsSlice t.mem 0 (input.encode ⟨n,-A⟩) := by
  have eq := cells
  change OutputsSlice s.mem 0 (.inl n :: (Rational.vector.encode (List.ofFn (flat (A.map Prod.fst))) ++
    Rational.vector.encode (List.ofFn (flat (A.map Prod.snd))))) at eq
  rw [outputsSlice_cons] at eq
  obtain ⟨xx,yy⟩ := splitCells eq.2
  rw [vectorSlice] at xx
  rw [vectorCells,List.length_cons,List.length_ofFn,show 0+1+(n*n+1) = 2+n*n by omega,vectorSlice] at yy
  obtain ⟨a,start,g,mat⟩ := setup_spec (A := A) zero cells fit
  have mem := (Frame.scratch start.within {i : Fin 48 | i < 32} (by decide)).mem_eq
  have l := layout fit
  let b := a.set 2 (.inl (n*n))
  have len := exec_wordMul (dst := 2) g.dim g.dim l.dim l.dim l.square
  obtain ⟨d,re,dx,k,f⟩ := neg_spec (s := b) (p := 2) (m := n*n)
    g.re g.one rfl (mat.re.keep rfl)
  have right := f.array (mat.im.keep (a := b) rfl) (Or.inr l.ordered)
  have ptr := exec_copy (dst := 4) (w := w) ((k 5 (by decide) (by decide) (by decide)).trans g.im)
    ((Nat.le_add_right ..).trans_lt mat.im.fit)
  let y := d.set 4 (.inl (imag n))
  obtain ⟨t,im,dy,r,z⟩ := neg_spec (s := y) (p := imag n) (m := n*n) rfl
    ((k 1 (by decide) (by decide) (by decide)).trans g.one)
    ((k 2 (by decide) (by decide) (by decide)).trans rfl) (right.keep rfl)
  have saved (i : ℕ) (hi : i < 2 ∨ i = 2+n*n) : t.mem i = s.mem i :=
    (z i (Or.inl (by unfold imag; omega))).trans ((f i (by omega)).trans (congrFun mem _))
  refine ⟨_,start.seq (len.seq (re.seq (ptr.seq im))),
    (r 0 (by decide) (by decide) (by decide)).trans
      ((k 0 (by decide) (by decide) (by decide)).trans g.zero),?_⟩
  exact restore ((saved 0 (by omega)).trans eq.1) ((saved 1 (by omega)).trans xx.1)
    ((saved _ (Or.inr rfl)).trans yy.1)
    ⟨z.array (dx.keep (a := y) rfl) (Or.inl l.ordered),dy⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Translate
