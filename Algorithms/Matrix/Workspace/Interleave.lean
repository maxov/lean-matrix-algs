import Algorithms.Machine.Record.Build
import Algorithms.Matrix.Workspace.Output
import Algorithms.Matrix.Workspace.Copy
import Algorithms.Matrix.Sparse.Encoding

/-! Convert three coordinate arrays to interleaved records in another
page. The source remains readable, including the weight vector. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t : Machine} {i j : Page} {p q r l : Slot}
  {A : COO m n z}

def entry (A : COO m n z) (i : Fin z) : Cells :=
  [.inl (A.row i).val,.inl (A.col i).val,.inr (A.value i)]

def records (A : COO m n z) := (List.finRange z).flatMap (entry A)

theorem records_length (A : COO m n z) : (records A).length = z*3 := by
  rw [records,Record.cells_length (entry A) (n := 3) (fun _ => rfl),List.length_finRange]

def readEntry : Block :=
  .seq (loadAt 8 11 7 3) <| .seq (loadAt 9 11 5 3) <|
    .seq (loadAt 10 11 6 3) (.op (.alu .wordAdd 3 ![3,1]))

def interleave (l p q r : Slot) (j : Page) : Program :=
  invokeWith [(1,33),(2,l),(3,32),(4,slot j),(7,p),(5,q),(6,r)]
    (Record.tabulate 3 2 4 1 [8,9,10] readEntry)

structure Addresses (a : ℕ) (s : Machine) (i : Page) (z : ℕ) (l p q r : Slot) : Prop where
  count : get s l = .inl z
  row : get s p = .inl (base a i+1)
  col : get s q = .inl (base a i+COO.columns z)
  value : get s r = .inl (base a i+COO.weights z)

theorem interleave_spec (h : Ready w a s) (ne : i ≠ j)
    (rows : m < 2^w) (cols : n < 2^w) (addr : Addresses a s i z l p q r)
    (mat : Packed a s i (COO.triplesEnc.encode A.triples)) :
    ∃ t, ExecWithin w (interleave l p q r j) s t (7+(z*15+2)) ∧
      Packed a t j (records A) ∧ Changed a s t j := by
  have size := mat.size
  rw [COO.triples_length,COO.height,COO.weights,COO.columns] at size
  have := separated a ne
  have := h.room i
  have := h.room j
  let P (mem : ℕ → Cell) := OutputsSlice mem (base a j) (records A)
  suffices ∃ t, ExecWithin w (interleave l p q r j) s t (7+(z*15+2)) ∧
      P t.mem ∧ Changed a s t j by
    obtain ⟨t,run,out,fr⟩ := this
    exact ⟨_,run,⟨by rw [records_length]; omega,out⟩,fr⟩
  unfold interleave
  apply page_spec P h (by simp only [List.map_cons,List.map_nil]; decide)
  intro d mem setup
  simp only [List.map_cons,List.map_nil,List.cons.injEq,h.ptr,h.zero,h.one,
    addr.count,addr.row,addr.col,addr.value] at setup
  obtain ⟨one,num,zero,dest,row,col,valAt,_⟩ := setup
  let I (k : ℕ) (e : D) := e.regs 3 = .inl k ∧
    (∀ x : Reg, x ∈ [1,2,5,6,7] → e.regs x = d.regs x) ∧
    OutputsSlice e.mem (base a i) (COO.triplesEnc.encode A.triples)
  have start : I 0 d := ⟨zero,fun _ _ => rfl,by rw [mem]; exact mat.data⟩
  have stable (k) (e u : D) (ok : I k e) (reg : ∀ x, x ≠ 4 → u.regs x = e.regs x)
      (rest : ∀ x : ℕ, x < base a j ∨ base a j+z*3 ≤ x → u.mem x = e.mem x) : I k u := by
    refine ⟨(reg _ (by decide)).trans ok.1,fun x hx => (reg _ ?_).trans (ok.2.1 x hx),
      Record.keepSlice ok.2.2 ?_⟩
    · intro eq; subst x; simp at hx
    intro x lo hi
    rw [COO.triples_length,COO.height,COO.weights,COO.columns] at hi
    exact rest x (by omega)
  have valid (k : Fin z) : Record.Valid w (entry A k) := by
    intro u hu
    simp only [entry,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl
    · exact decide_eq_true ((A.row k).isLt.trans rows)
    · exact decide_eq_true ((A.col k).isLt.trans cols)
    rfl
  have next (k : Fin z) (e : D) (ok : I k.val e) : ∃ u,
      ExecWithin w readEntry e u 7 ∧ I (k.val+1) u ∧ u.regs 4 = e.regs 4 ∧
        u.mem = e.mem ∧ [8,9,10].map u.regs = entry A k := by
    have ar := (COO.unpack_arrays ok.2.2).2
    have rr := exec_loadWordAt (dst := 8) (tmp := 11)
      ((ok.2.1 7 (by decide)).trans row) ok.1 (by omega : base a i+1+k.val < 2^w)
      ((A.row k).isLt.trans rows) (ar.row k)
    let d₁ := (e.set 11 (.inl (base a i+1+k.val))).set 8 (.inl (A.row k).val)
    have cc := exec_loadWordAt (s := d₁) (w := w) (dst := 9) (tmp := 11) (base := 5)
      (index := 3) (a := base a i+COO.columns z) (i := k.val)
      ((ok.2.1 5 (by decide)).trans col) ok.1 (by unfold COO.columns; omega)
      ((A.col k).isLt.trans cols) (ar.col k)
    let d₂ := (d₁.set 11 (.inl (base a i+COO.columns z+k.val))).set 9 (.inl (A.col k).val)
    have vv := exec_loadFieldAt (s := d₂) (w := w) (dst := 10) (tmp := 11) (base := 6)
      (index := 3) (a := base a i+COO.weights z) (i := k.val)
      ((ok.2.1 6 (by decide)).trans valAt) ok.1 (by unfold COO.weights COO.columns; omega)
      (ar.weight k)
    let d₃ := (d₂.set 11 (.inl (base a i+COO.weights z+k.val))).set 10 (.inr (A.value k))
    have inc := exec_wordAdd (x := d₃) (w := w) (dst := 3) (a := 3) (b := 1)
      (u := k.val) (v := 1) ok.1 ((ok.2.1 1 (by decide)).trans one) (by omega)
    refine ⟨d₃.set 3 (.inl (k.val+1)),(rr.seq (cc.seq (vv.seq inc))).within,
      ⟨rfl,?_,ok.2.2⟩,rfl,rfl,rfl⟩
    intro x hx
    have eq := ok.2.1 x hx
    simp at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> exact eq
  obtain ⟨e,run,_,out,fr⟩ := Record.tabulate_spec (body := readEntry)
    (idx := 3) (len := 2) (is := [8,9,10]) (one := 1) (entry A) (fun _ => rfl)
    valid (by decide) (by decide) (by omega) (by simp; omega) I
    (fun _ _ ok => ⟨ok.1,(ok.2.1 2 (by decide)).trans num,(ok.2.1 1 (by decide)).trans one⟩)
    start dest stable next
  exact ⟨_,run,out,fun u hu => fr u (by simp; omega)⟩

theorem Addresses.keep {k : Page} (addr : Addresses a s i z l p q r) (g : Changed a s t k) :
    Addresses a t i z l p q r := by
  constructor <;> rw [g.regs]
  · exact addr.count
  · exact addr.row
  · exact addr.col
  exact addr.value

theorem copyWeights_spec (h : Ready w a s) (ne : i ≠ j)
    (addr : Addresses a s i z l p q r)
    (mat : Packed a s i (COO.triplesEnc.encode A.triples)) :
    ∃ t, ExecWithin w (copyFrom l r j) s t (4+(1+(z*7+2))) ∧
      Stored a t j A.value ∧ Changed a s t j := by
  have size := mat.size
  rw [COO.triples_length,COO.height] at size
  have := separated a ne
  have := h.room i
  exact copyFrom_spec h addr.count addr.value (COO.unpack_arrays (s := { regs := fun _ => .inl 0, mem := s.mem }) mat.data).2.weight
    (by unfold COO.weights COO.columns at size; omega) (by omega) (by omega)

end
end MatrixAlgorithms.Workspace
