import Algorithms.Laplacian.Factor.Storage.Output.Pack

namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

open MatrixAlgorithms.SparseFactor MatrixAlgorithms.Operator
variable {w n z f B p : ℕ} {s t : D} {l : List (Edit n)} {d : Vec n}

structure Send (n f B p z : ℕ) (s : D) : Prop extends Bounds s z where
  zero : s.regs 0 = .inl 0
  start : s.regs 4 = .inl p
  ret : s.regs 7 = .inl p
  row : s.regs 12 = .inl (dst f)
  col : s.regs 13 = .inl (src f B)
  weight : s.regs 20 = .inl (val f B)
  pivot : s.regs 21 = .inl (piv f B)
  dim : s.regs 14 = .inl n
  size : s.regs 16 = .inl (3*z+n+4)

def send : Block :=
  .seq (Dense.putWord 16) <| .seq packEdits <|
  .seq (.op (.copy 2 14)) (COO.appendArray 21)

theorem send_spec (h : Send n f B p l.length s)
    (data : Edits f B l s) (diag : Holds s (piv f B) d)
    (cap : l.length ≤ B) (sep : p+4 ≤ f) (fit : piv f B+n < 2^w) :
    ∃ t, Exec w send s t (21*l.length+7*n+29) ∧
      OutputsSlice t.mem p (cellsEnc.encode (cells l d)) ∧ t.regs 7 = .inl p ∧
      t.regs 0 = .inl 0 ∧ (∀ j, j < p → t.mem j = s.mem j) ∧
      t.regs 4 = .inl (p+(cellsEnc.encode (cells l d)).length) := by
  have e : piv f B = f+1+B+B+B := rfl
  have count : COO.height l.length = l.length+1+1+l.length+1+l.length := rfl
  let size := 3*l.length+n+4
  let u := (s.write p (.inl size)).set 4 (.inl (p+1))
  have put := Dense.put_spec h.start h.one h.size (by omega : size < 2^w) (by omega)
  have old (i) (hi : i ≠ p) : u.mem i = s.mem i := Function.update_of_ne hi _ _
  have tab : Edits f B l u :=
    ⟨fun i => (old _ (by unfold dst; omega)).trans (data.row i),
      fun i => (old _ (by unfold src dst; omega)).trans (data.col i),
      fun i => (old _ (by unfold val src dst; omega)).trans (data.weight i)⟩
  obtain ⟨y,pack,next,triples,k,mem⟩ := packEdits_spec (s := u) (p := p+1) ⟨h.one,h.len⟩
    rfl h.row h.col h.weight tab cap (by omega) fit
  have copy := exec_copy (dst := 2) ((k 14 (by decide) (by decide)).trans h.dim)
    (by omega : n < 2^w)
  let g := y.set 2 (.inl n)
  have py : Holds g (piv f B) d := fun i =>
    (mem _ (by omega)).trans ((old _ (by omega)).trans (diag i))
  obtain ⟨t,run,last,len,vec,kt,mt⟩ := COO.appendArray_spec (s := g) (src := 21)
    (p := p+1+COO.height l.length) (x := fun i => .inr (d i))
    ⟨(k 1 (by decide) (by decide)).trans h.one,rfl⟩ next
    ((k 21 (by decide) (by decide)).trans h.pivot)
    (by decide) (by decide) (by omega) fit py (fun _ => rfl)
  rw [show 21*l.length+7*n+29 = 2+((21*l.length+20)+(1+(2+((1+(n*7+2))+1)))) by omega]
  refine ⟨_,put.seq (pack.seq (copy.seq run)),?_,
    (kt 7 (by decide) (by decide)).trans ((k 7 (by decide) (by decide)).trans h.ret),
    (kt 0 (by decide) (by decide)).trans ((k 0 (by decide) (by decide)).trans h.zero),
    fun j hj => (mt _ (by omega)).trans ((mem _ (by omega)).trans (old _ hj.ne)),by
      rw [cells_encode,List.length_cons,cells_length,last]
      congr 1
      omega⟩
  rw [cells_encode,outputsSlice_cons,cells_length]
  refine ⟨(mt _ (by omega)).trans ((mem _ (by omega)).trans (Function.update_self _ _ _)),?_⟩
  unfold cells
  apply joinSlices
  · apply keepSlice triples
    intro i hi
    rw [COO.triples_length] at hi
    exact mt _ (by omega)
  rw [COO.triples_length]
  exact vector_slice.mpr ⟨len,vec⟩

end
end GraphAlgorithms.Elim.Incidence.Machine
