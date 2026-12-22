import Algorithms.Matrix.Indexed.BoundaryLevel

/-! Packed boundary input. The output vector starts at cell four and is followed by one scratch cell, the shared edge list and the owner tables. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Boundary
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {m n p q r w : ℕ} {s t : D} {owner : Fin m → Option (Fin n)} {d : Option (Fin n) → ℝ}

variable {es : List (Edge m)} {ls : List (Fin m → Option (Fin n))}

def limit (es : List (Edge m)) (ls : List (Fin m → Option (Fin n))) :=
  first n es + (ls.flatMap labels).length

def header (es : List (Edge m)) (ls : List (Fin m → Option (Fin n))) : Cells :=
  [.inl (m+1),.inl (limit es ls),.inl (start n),.inl (first n es)]

def input (es : List (Edge m)) (ls : List (Fin m → Option (Fin n))) :=
  header es ls ++ (.inl n :: (List.replicate (n+1) (.inr 0) ++
    (cells es ++ ls.flatMap labels)))

theorem input_length (es : List (Edge m)) (ls : List (Fin m → Option (Fin n))) :
    (input es ls).length = limit es ls := by
  simp [input,header,limit,first,start]
  omega

theorem limit_eq (es : List (Edge m)) (ls : List (Fin m → Option (Fin n))) :
    limit es ls = 6+n+es.length*3+ls.length*(m+1) := by
  rw [limit,first,start,cells_length,Record.cells_length labels labels_length]
  omega

def boot : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.copy 18 0)) <|
  .seq (Record.read 18 1 [16,15,14,12]) <|
  .seq (.op (.alu .wordAdd 5 ![18,1])) (.op (.copy 6 12))

theorem boot_spec (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 (input es ls))
    (size : m+1 < 2^w) (fit : limit es ls < 2^w) :
    ∃ t, Exec w boot s t 12 ∧ Context w 5 (start n) (limit es ls) (first n es) es
      (0 : Option (Fin n) → ℝ) t ∧ t.regs 18 = .inl 4 ∧ t.mem 4 = .inl n ∧
      OutputsSlice t.mem (first n es) (ls.flatMap labels) := by
  have lo : first n es ≤ limit es ls := Nat.le_add_right ..
  have mid : start n ≤ first n es := Nat.le_add_right ..
  have small : 5 < start n := by unfold start; omega
  obtain ⟨head,rest⟩ := Record.unpack (args := header es ls) stored
  change OutputsSlice s.mem 4 (.inl n :: _) at rest
  rw [outputsSlice_cons] at rest
  obtain ⟨vec,rest'⟩ := splitCells rest.2
  rw [List.length_replicate,← Nat.add_assoc] at rest'
  obtain ⟨edges,rows⟩ := splitCells rest'
  have out : Totals s 5 (0 : Option (Fin n) → ℝ) := by
    intro i
    have lt := key_le i
    exact (vec (key i) (by simp; omega)).trans (List.getElem_replicate ..)
  let u := (s.set 1 (.inl 1)).set 18 (.inl 0)
  obtain ⟨v,read,ptr,vals,keep,mem⟩ := Record.read_spec (s := u) (ptr := 18) (one := 1)
    [16,15,14,12] (p := 0) rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by simp; omega : 0+([16,15,14,12] : List Reg).length < 2^w) rfl
    (show Record.Packed u 0 (header es ls) from head)
    (by simp [Record.Valid,header,admissible,size,fit,mid.trans_lt (lo.trans_lt fit),lo.trans_lt fit])
  simp only [List.map_cons,List.map_nil,header,List.cons.injEq] at vals
  obtain ⟨stride,lim,base,stop,_⟩ := vals
  have one : v.regs 1 = .inl 1 := keep 1 (by decide) (by decide)
  have inc := exec_wordAdd (dst := 5) (u := 4) ptr one (by omega : 4+1 < 2^w)
  have save := exec_copy (s := v.set 5 (.inl 5)) (a := 12) (dst := 6) stop (lo.trans_lt fit)
  change v.mem = s.mem at mem
  have copy := exec_copy (s := s.set 1 (.inl 1)) (a := 0) (dst := 18) (n := 0) zero (by omega : 0 < 2^w)
  have run : Exec w boot s _ 12 := (exec_word (by omega : 1 < 2^w)).seq (copy.seq (read.seq (inc.seq save)))
  refine ⟨_,run,⟨one,rfl,rfl,stop,base,lim,stride,by unfold start; omega,
    Column.keep out (fun _ => congrFun mem _),?_,by unfold start at *; omega,lo.trans_lt fit,fit⟩,ptr,(congrFun mem _).trans rest.1,?_⟩
  · exact Record.keepSlice edges (fun j _ _ => congrFun mem j)
  exact Record.keepSlice rows (fun j _ _ => congrFun mem j)

end MatrixAlgorithms.Indexed.Boundary
