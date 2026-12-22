import Algorithms.Graph.Incidence.Compress
import Algorithms.Machine.IntegerSearch.FieldBits
import Algorithms.Machine.Record.Prepend

/-! Compute the bit width of the vertex and capacity budget by a sum
and field doubling. No power of two needs to fit in a word. -/
noncomputable section
namespace GraphAlgorithms.Edges
open MatrixAlgorithms MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {n m k w p : ℕ} {s : D} {G : Graph n m} {j : Fin k → Fin m}

def budget (n : ℕ) (total : ℝ) := 2*total + ((4*n^3 : ℕ) : ℝ)

def budgetBits (n : ℕ) (total : ℝ) := (4*n^3+⌈2*total⌉₊).log2+1

def budgetSlots : Fin 4 ↪ Reg := Fin.castLEEmb (by decide)

def formBudget : Block :=
  .seq (.op (.load 8 14)) <| .seq (.op (.alu .toField 8 ![8])) <|
  .seq (.op (.alu .mul 9 ![8,8])) <| .seq (.op (.alu .mul 9 ![9,8])) <|
  .seq (.op (.alu .add 9 ![9,9])) <| .seq (.op (.alu .add 9 ![9,9])) <|
  .seq (.op (.alu .add 11 ![11,11])) (.op (.alu .add 0 ![11,9]))

theorem formBudget_spec {x : ℝ} (ptr : s.regs 14 = .inl p) (size : s.mem p = .inl n)
    (acc : s.regs 11 = .inr x) (fit : p < 2^w) (hn : n < 2^w) :
    ∃ t, Exec w formBudget s t 8 ∧ t.regs 0 = .inr (budget n x) ∧
      Frame {0,8,9,11} ∅ s t := by
  have read := exec_read (dst := 8) ptr size fit (decide_eq_true hn)
  let d := s.set 8 (.inl n)
  have cast := exec_toField (s := d) (a := 8) (i := n) (dst := 8) rfl hn
  let e := d.set 8 (.inr n)
  have field : e.regs 8 = .inr (n:ℝ) := rfl
  have sq := exec_mul (w := w) (dst := 9) field field
  let f := e.set 9 (.inr ((n:ℝ)*n))
  have cube := exec_mul (s := f) (w := w) (dst := 9) (a := 9) (b := 8)
    (x := (n:ℝ)*n) (y := n) rfl rfl
  let z := (n:ℝ)*n*n
  let a := f.set 9 (.inr z)
  have dbl := exec_add (s := a) (w := w) (dst := 9) (a := 9) (b := 9) (x := z) (y := z) rfl rfl
  let b := a.set 9 (.inr (z+z))
  have four := exec_add (s := b) (w := w) (dst := 9) (a := 9) (b := 9)
    (x := z+z) (y := z+z) rfl rfl
  let c := b.set 9 (.inr (z+z+(z+z)))
  have twice := exec_add (s := c) (w := w) (dst := 11) (a := 11) (b := 11)
    (x := x) (y := x) acc acc
  let u := c.set 11 (.inr (x+x))
  have add := exec_add (s := u) (w := w) (dst := 0) (a := 11) (b := 9)
    (x := x+x) (y := z+z+(z+z)) rfl rfl
  have eq : x+x+(z+z+(z+z)) = budget n x := by unfold budget z; push_cast; ring
  rw [eq] at add
  have run : Exec w formBudget s (u.set 0 (.inr (budget n x))) 8 :=
    read.seq (cast.seq (sq.seq (cube.seq (dbl.seq (four.seq (twice.seq add))))))
  exact ⟨_,run,rfl,Frame.scratch run.within _ (by decide)⟩

def bits (G : Graph n m) := budgetBits n (∑ i, G.inUnits.weight i)

def computeBits : Block :=
  .seq (.op (.copy 4 6)) <| .seq Kernel.sum <| .seq formBudget (fieldBits budgetSlots)

theorem computeBits_spec (head : Bounds s m) (atW : s.regs 6 = .inl (COO.weights m))
    (ptr : s.regs 14 = .inl (COO.height m)) (size : s.mem (COO.height m) = .inl n)
    (values : Holds s (COO.weights m) G.inUnits.weight)
    (room : COO.height m < 2^w) (hn : n < 2^w) (fit : bits G < 2^w) :
    ∃ t, ExecWithin w computeBits s t (6*m+4*bits G+22) ∧
      t.regs 3 = .inl (bits G) ∧ t.regs 14 = .inl (COO.height m) ∧
      t.regs 1 = .inl 1 ∧ t.mem = s.mem := by
  unfold COO.height at room
  have move := exec_copy (dst := 4) atW (by omega : COO.weights m < 2^w)
  let d := s.set 4 (.inl (COO.weights m))
  obtain ⟨e,pass,acc,keep,mem⟩ := Kernel.sum_spec (s := d) (x := G.inUnits.weight)
    (p := COO.weights m) ⟨head.one,head.len⟩ rfl (by omega : m < 2^w) room.le values
  have hp := (keep 14 (by decide)).trans ptr
  obtain ⟨f,make,amount,frame⟩ := formBudget_spec hp ((congrFun mem _).trans size) acc room hn
  let total := ∑ i, G.inUnits.weight i
  have pos : 0 ≤ total := Finset.sum_nonneg fun i _ => G.inUnits.nonneg _
  have nn : 0 ≤ budget n total := add_nonneg (by positivity) (Nat.cast_nonneg _)
  have eq : ⌈budget n total⌉₊.log2+1 = bits G := by
    rw [budget,Nat.ceil_add_natCast (by positivity),Nat.add_comm _ (4*n^3)]
    rfl
  have one := (frame.reg 1 (by decide)).trans ((keep 1 (by decide)).trans head.one)
  obtain ⟨t,loop,count,_,fr⟩ := fieldBits_spec (u := budgetSlots) amount one nn (eq.trans_lt fit)
  rw [eq] at loop count
  exact ⟨_,(move.within.seq (pass.seq (make.within.seq loop.within))).mono (by omega),
    count,(fr.reg 14 (by decide)).trans ((frame.reg 14 (by decide)).trans hp),
    (fr.reg 1 (by decide)).trans one,fr.mem_eq.trans (frame.mem_eq.trans mem)⟩


def prepareGraph : Block :=
  .seq reduceGraph <| .seq computeBits (Record.prepend 14 1 [3])

def preparedEnc := encProd encWord reducedEnc

theorem prepareGraph_spec (h : Indexed.Select.Selection G.inUnits.weight j)
    (zero : s.regs 0 = .inl 0) (stored : OutputsSlice s.mem 0 (graphEnc.encode ⟨n,m,G⟩))
    (hn : n < 2^w) (room : COO.width m+1+4*(k+1) < 2^w) (fit : bits G < 2^w) :
    ∃ t, ExecWithin w prepareGraph s t (71*m+4*bits G+98) ∧
      slice 14 preparedEnc w (bits G,reduced G j) t ∧
      t.regs 14 = .inl (COO.height m-1) ∧
      ∀ i, i < COO.weights m-1 ∨ COO.width m+1+4*(k+1) ≤ i → t.mem i = s.mem i := by
  obtain ⟨d,run,⟨a,addr,_,len,arr,valid⟩,out,head,base,ptr,values⟩ :=
    reduceGraph_state h zero stored hn room
  rw [ptr,Sum.inl.injEq] at addr
  subst a
  have size : d.mem (COO.height m) = .inl n := by
    rw [reduced_cells,outputsSlice_cons] at arr
    exact arr.1
  have less : COO.height m < 2^w := by unfold COO.width at room; omega
  obtain ⟨e,countBits,ct,atN,one,mem⟩ := computeBits_spec head base ptr size values less hn fit
  let p := COO.height m-1
  have eq : p+1 = COO.height m := by unfold p COO.height COO.weights; omega
  have xs : OutputsSlice e.mem (p+1) (reducedEnc.encode (reduced G j)) := by
    rw [eq,mem]; exact arr
  have ok : Record.Valid w [Sum.inl (β := ℝ) (bits G)] := by
    intro c hc
    obtain rfl := List.mem_singleton.mp hc
    exact decide_eq_true fit
  obtain ⟨t,save,cursor,data,fr⟩ := Record.prepend_spec (ptr := 14) (one := 1)
    (p := p) [3] (by change e.regs 14 = .inl (p+1); rw [eq,atN]) one
    (by decide) (by decide) (by change p+1 < _; omega) (by simp [ct]) ok xs
  refine ⟨t,(run.seq (countBits.seq save.within)).mono (by change _ + (_ + 2*1) ≤ _; omega),
    ⟨p,cursor,by omega,?_,data,?_⟩,cursor,?_⟩
  · change p+(Sum.inl (bits G) :: reducedEnc.encode (reduced G j)).length ≤ _
    rw [List.length_cons]; omega
  · intro c hc
    rcases List.mem_append.mp hc with h|h
    · exact ok _ h
    exact valid _ h
  intro i hi
  have bound : i < p ∨ COO.height m ≤ i := by unfold p; unfold COO.width at hi; unfold COO.height at hi ⊢; omega
  exact (fr.mem i (by simp; omega)).trans ((congrFun mem i).trans (out i (by
    unfold COO.width COO.height at hi; omega)))

def preparedInput (a : Input) := (bits a.G,reduceInput a)

theorem prepareGraph_time : Realizes prepareGraph
    (fun w a s => reduceReady w a s ∧ bits a.G < 2^w) (slice 14 preparedEnc)
    preparedInput (fun a => 71*a.m+4*bits a.G+98)
    (fun s t => ∃ a, OutputsSlice s.mem 0 (graphEnc.encode a) ∧
      ∀ i, i < COO.weights a.m-1 ∨ COO.width a.m+1+4*(a.m+1) ≤ i → t.mem i = s.mem i) := by
  rintro w a _ ⟨⟨⟨_,_,rfl⟩,room⟩,fit⟩
  have := Indexed.Select.length_le a.G.inUnits.weight
  obtain ⟨t,run,out,_,rest⟩ := prepareGraph_spec (G := a.G) (Indexed.Select.selection _)
    rfl (initial_slice _) (by omega : a.n < 2^w) (by omega) fit
  exact ⟨t,run,out,a,initial_slice _,fun i h => rest _ (by omega)⟩

theorem prepareGraph_work : UniformComputableInOLogWord graphEnc preparedEnc preparedInput
    (fun a => a.n+a.m+bits a.G) (· + 1) := by
  apply prepareGraph_time.work (k := 8) (c := 99) (by decide) (by decide) (by decide) _
    (fun _ => by omega)
  intro a w hw fit
  obtain ⟨wide,room⟩ := space_of_width hw
  exact ⟨⟨⟨wide,fit,rfl⟩,by unfold COO.width COO.height COO.weights COO.columns; omega⟩,by omega⟩

end GraphAlgorithms.Edges
