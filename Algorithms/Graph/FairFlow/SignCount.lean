import Algorithms.Graph.FairFlow.Bits
import Algorithms.Machine.Algebraic.WordProduct
import Algorithms.Graph.Incidence.Budget
import Algorithms.Machine.Randomness.Online.Prefill

/-! Read the sampling budget, vertex count and retained edge count
from the prepared graph. The random table starts just beyond it. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {s : D} {b n k p w : ℕ}

def signFactor := 72*6144*7

private theorem count_product (x y b n : ℕ) :
    b * (x*b * (y*b * (3*b + (7+3*b+b)) * n)) =
    n * ([b,b,b,b+1,x*y*7] : List ℕ).prod := by
  simp only [List.prod_cons,List.prod_nil]
  ring

theorem signCount_product (b n : ℕ) : signCount b n = n * [b,b,b,b+1,signFactor].prod :=
  count_product 72 6144 b n


def countSigns : Block :=
  .seq (.op (.const 3 (.word 1))) <| .seq (.op (.load 6 14)) <|
  .seq (loadAt 1 7 14 3) <| .seq (.op (.alu .wordAdd 7 ![6,3])) <|
  .seq (.op (.const 8 (.word signFactor))) (wordProduct 1 [6,6,6,7,8])

theorem countSigns_spec (ptr : s.regs 14 = .inl p) (bits : s.mem p = .inl b)
    (vertices : s.mem (p+1) = .inl n) (pos : 0 < b) (addr : p+1 < 2^w)
    (hn : n < 2^w) (hb : b+1 < 2^w) (wide : signFactor < 2^w)
    (fit : signCount b n < 2^w) :
    ∃ t, Exec w countSigns s t 11 ∧ t.regs 1 = .inl (signCount b n) ∧
      t.regs 3 = .inl 1 ∧ t.regs 14 = .inl p ∧ t.mem = s.mem := by
  have one := exec_word (s := s) (dst := 3) (by omega : 1 < 2^w)
  let a := s.set 3 (.inl 1)
  have read := exec_read (s := a) (dst := 6) (addr := 14) ptr bits
    (by omega : p < 2^w) (decide_eq_true (by omega : b < 2^w))
  let d := a.set 6 (.inl b)
  have load := exec_loadWordAt (s := d) (base := 14) (index := 3) (dst := 1) (tmp := 7)
    ptr rfl addr hn vertices
  let e := (d.set 7 (.inl (p+1))).set 1 (.inl n)
  have add := exec_wordAdd (x := e) (a := 6) (b := 3) (dst := 7) rfl rfl hb
  let f := e.set 7 (.inl (b+1))
  have init := exec_word (s := f) (dst := 8) wide
  let z := f.set 8 (.inl signFactor)
  rw [signCount_product] at fit
  obtain ⟨t,mul,out,fr⟩ := wordProduct_spec (s := z) (dst := 1) (n := n)
    [6,6,6,7,8] [b,b,b,b+1,signFactor] rfl rfl (by decide) (by
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      have h : 0 < signFactor := by decide
      omega) fit
  rw [← signCount_product] at out
  exact ⟨t,one.seq (read.seq (load.seq (add.seq (init.seq mul)))),out,
    fr.reg 3 (by decide),(fr.reg 14 (by decide)).trans ptr,fr.mem_eq⟩


def signSlots : Fin 6 ↪ Reg := Fin.castLEEmb (by decide)

def positionSigns : Block :=
  .seq (.op (.const 2 (.word 3))) <| .seq (.op (.alu .wordAdd 2 ![14,2])) <|
  .seq (.op (.load 7 2)) <| .seq (.op (.alu .wordAdd 7 ![7,3])) <|
  .seq (.op (.alu .wordAdd 7 ![7,7])) <| .seq (.op (.alu .wordAdd 7 ![7,7])) <|
  .seq (.op (.alu .wordAdd 2 ![2,7])) (.op (.const 0 (.word 0)))

theorem positionSigns_spec {src : Online.Source} (ptr : s.regs 14 = .inl p)
    (edges : s.mem (p+3) = .inl k) (one : s.regs 3 = .inl 1) (len : s.regs 1 = .inl n)
    (space : p+3+4*(k+1)+n < 2^src.width) :
    ∃ t, Exec src.width positionSigns s t 8 ∧
      Online.Buffer.Input src signSlots (p+3+4*(k+1)) n t ∧ t.mem = s.mem := by
  let d := k+1+(k+1)
  have eq : d+d = 4*(k+1) := by unfold d; omega
  unfold positionSigns
  refine ⟨_,thenDo 7 (exec_word (by omega : 3 < 2^src.width)) <|
    thenDo 6 (exec_wordAdd (u := p) (v := 3) ?_ ?_ (by omega)) <|
    thenDo 5 (exec_read (a := p+3) (v := .inl k) ?_ ?_ (by omega)
      (decide_eq_true (by omega : k < 2^src.width))) <|
    thenDo 4 (exec_wordAdd (u := k) (v := 1) ?_ ?_ (by omega)) <|
    thenDo 3 (exec_wordAdd (u := k+1) (v := k+1) ?_ ?_ (by omega)) <|
    thenDo 2 (exec_wordAdd (u := d) (v := d) ?_ ?_ (by omega)) <|
    thenDo 1 (exec_wordAdd (u := p+3) (v := d+d) ?_ ?_ (by omega))
      (exec_word (Nat.two_pow_pos _)),⟨space,rfl,len,?_,one⟩,rfl⟩
  all_goals first | rfl | exact ptr | exact edges | exact one | rw [← eq]; rfl

def prepareSigns : Block := .seq Edges.prepareGraph (.seq countSigns positionSigns)

def signBase (m k : ℕ) := COO.width m+1+4*(k+1)

theorem signBase_eq (m k : ℕ) : signBase m k = COO.height m-1+3+4*(k+1) := by
  unfold signBase COO.width COO.height COO.weights; omega

theorem prepareSigns_spec {m : ℕ} {src : Online.Source} {G : Graph n m} {j : Fin k → Fin m}
    (h : Indexed.Select.Selection G.inUnits.weight j)
    (zero : s.regs 0 = .inl 0) (input : OutputsSlice s.mem 0 (Edges.graphEnc.encode ⟨n,m,G⟩))
    (hn : n < 2^src.width) (hb : b+1 < 2^src.width) (wide : signFactor < 2^src.width)
    (bits : Edges.bits G = b) (space : signBase m k+signCount b n < 2^src.width) :
    ∃ t, ExecWithin src.width prepareSigns s t (71*m+4*b+117) ∧
      t.regs 14 = .inl (COO.height m-1) ∧
      Online.Buffer.Input src signSlots (signBase m k) (signCount b n) t ∧
      OutputsSlice t.mem (COO.height m-1) (Edges.preparedEnc.encode (b,Edges.reduced G j)) ∧
      ∀ i, signBase m k ≤ i → t.mem i = s.mem i := by
  have room : COO.width m+1+4*(k+1) < 2^src.width := by unfold signBase at space; omega
  have pos : 0 < b := by rw [← bits,Edges.bits,Edges.budgetBits]; omega
  obtain ⟨d,setup,⟨a,base,_,_,data,_⟩,ptr,keep⟩ :=
    Edges.prepareGraph_spec h zero input hn room (by omega)
  rw [ptr,Sum.inl.injEq] at base
  subst a
  rw [bits] at data setup
  have cells := data
  change OutputsSlice _ _ (Sum.inl b :: Edges.reducedEnc.encode (Edges.reduced G j)) at cells
  rw [Edges.reduced_cells,COO.compressed,index_cells,List.cons_append,
    outputsSlice_cons,outputsSlice_cons,outputsSlice_cons,outputsSlice_cons] at cells
  rw [signBase_eq] at space ⊢
  obtain ⟨e,count,len,one,addr,mem⟩ := countSigns_spec ptr cells.1 cells.2.1 pos
    (by omega : COO.height m-1+1 < 2^src.width) hn hb wide (by omega)
  obtain ⟨t,go,ready,rest⟩ := positionSigns_spec (src := src) addr
    ((congrFun mem _).trans cells.2.2.2.1) one len space
  refine ⟨t,(setup.seq (count.seq go).within).mono (by omega),
    (Frame.saved go.within 14 (by decide)).trans addr,ready,by rw [rest,mem]; exact data,?_⟩
  intro i hi
  rw [rest,mem]
  exact keep i (.inr (by change signBase m k ≤ i; rw [signBase_eq]; exact hi))

end GraphAlgorithms.Congestion.Network
