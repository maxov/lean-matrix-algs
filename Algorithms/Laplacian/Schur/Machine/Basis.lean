import Algorithms.Laplacian.Schur.Machine.Half
import Algorithms.Matrix.Elimination.PivotUpdate

/-! Initialize one basis vector and sweep the uncompressed edit table
in either direction. The table need not be copied or repacked. -/
noncomputable section
namespace GraphAlgorithms.Schur.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.SparseFactor
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {n w p r z : ℕ} {s t : D} {i : Fin n}

private def unitEntry : Block := .seq (.op (.copy 9 3)) Elimination.delta

def basis : Block :=
  .seq (.op (.copy 2 18)) <| .seq (.op (.copy 4 22)) (update unitEntry)

theorem basis_spec (one : s.regs 1 = .inl 1) (dest : s.regs 22 = .inl r)
    (dim : s.regs 18 = .inl n) (idx : s.regs 17 = .inl i.val) (room : r+n < 2^w) :
    ∃ t, Exec w basis s t (2+(1+(n*9+2))) ∧
      Holds t r (Pi.single i 1 : Vec n) ∧ Outside s t r n := by
  let d := (s.set 2 (.inl n)).set 4 (.inl r)
  have fit : n < 2^w := by omega
  have eval (j : Fin n) (e : D)
      (h : Prefix d r (fun a => .inr ((Pi.single i 1 : Vec n) a)) j.val e) :
      ∃ f, Exec w unitEntry e f 4 ∧ f.regs 8 = .inr ((Pi.single i 1 : Vec n) j) ∧
        f.regs 3 = .inl j.val ∧ Keep e f ∧ f.mem = e.mem := by
    have step := exec_copy (dst := 9) h.idx (j.isLt.trans fit)
    obtain ⟨f,run,out,g⟩ := Elimination.delta_spec (s := e.set 9 (.inl j.val)) (i := j) (k := i)
      fit rfl ((h.keep 17 (by decide)).trans idx)
    refine ⟨_,step.seq run,?_,(g.reg 3 (by decide)).trans h.idx,?_,g.mem_eq⟩
    · simpa [Matrix.one_apply,Pi.single_apply] using out
    intro l hl
    obtain ⟨_,h8,h9,_⟩ := protected_ne hl
    exact (g.reg l (by simp [h8])).trans (Function.update_of_ne h9 _ _)
  obtain ⟨t,run,_,data,_,frame⟩ := update_spec (s := d) (p := r) (v := (Pi.single i 1 : Vec n))
    ⟨one,rfl⟩ rfl fit room.le rfl eval
  have ptr := exec_copy (s := s.set 2 (.inl n)) (dst := 4) (a := 22) (n := r) dest
    (by omega : r < 2^w)
  refine ⟨_,?_,data,frame⟩
  unfold basis
  rw [show 2 = 1+1 by decide,Nat.add_assoc]
  exact (exec_copy dim fit).seq (ptr.seq run)

private def openPass (back : Bool) : Block :=
  .seq (.op (.copy 2 16)) <| .seq (.op (.copy 4 22)) <| .seq (.op (.copy 12 22)) <|
  .seq (.op (.alu .wordMul 9 ![18,18])) <| .seq (.op (.alu .wordAdd 9 ![9,1])) <|
  .seq (.op (.alu .wordAdd 6 ![23,9])) <|
  .seq (.op (.copy 7 (if back then 6 else 23))) <|
  .seq (.op (.copy 5 (if back then 23 else 6))) (.op (.alu .wordAdd 6 ![6,9]))

private theorem openPass_spec (back : Bool) (one : s.regs 1 = .inl 1)
    (dest : s.regs 22 = .inl r) (dim : s.regs 18 = .inl n)
    (len : s.regs 16 = .inl z) (base : s.regs 23 = .inl (rows p n))
    (sep : vals p n+z ≤ r) (room : r+n < 2^w) :
    ∃ t, Exec w (openPass back) s t 9 ∧
      COO.Pointers t z (if back then cols p n else rows p n)
        (if back then rows p n else cols p n) (vals p n) r r ∧ t.mem = s.mem := by
  have c : rows p n+(n*n+1) = cols p n := (Nat.add_assoc ..).symm
  have v : cols p n+(n*n+1) = vals p n := (Nat.add_assoc ..).symm
  unfold openPass
  cases back <;> refine ⟨_,thenDo 8 (exec_copy len (by omega)) <|
    thenDo 7 (exec_copy (n := r) (by exact dest) (by omega)) <|
    thenDo 6 (exec_copy (n := r) (by exact dest) (by omega)) <|
    thenDo 5 (exec_wordMul (i := n) (j := n) (by exact dim) (by exact dim)
      (by omega) (by omega) (by omega)) <|
    thenDo 4 (exec_wordAdd (u := n*n) (v := 1) rfl (by exact one) (by omega)) <|
    thenDo 3 (exec_wordAdd (u := rows p n) (v := n*n+1) (by exact base) rfl (by omega)) <|
    thenDo 2 (exec_copy (n := _) ?_ ?_) <| thenDo 1 (exec_copy (n := _) ?_ ?_)
      (exec_wordAdd (u := cols p n) (v := n*n+1) ?_ rfl (by omega)),
    ⟨⟨one,rfl⟩,rfl,rfl,?_,rfl,rfl⟩,rfl⟩
  all_goals first | exact base | omega | simp [Data.set,c,v]
  all_goals omega

def applyEdits (back : Bool) : Block := .seq (openPass back) (scatter (SparseFactor.term back))

theorem applyEdits_spec (back : Bool) (l : List (Edit n)) (one : s.regs 1 = .inl 1)
    (dest : s.regs 22 = .inl r) (dim : s.regs 18 = .inl n)
    (len : s.regs 16 = .inl l.length) (base : s.regs 23 = .inl (rows p n))
    (table : COO.Arrays s (rows p n) (cols p n) (vals p n) (entries l))
    {x : Vec n} (vec : Holds s r x)
    (sep : vals p n+l.length ≤ r) (room : r+n < 2^w) :
    ∃ t, Exec w (applyEdits back) s t (9+(1+(l.length*(if back then 18 else 16)+2))) ∧
      Holds t r (run (if back then transposed l else l) x) ∧ Outside s t r n := by
  obtain ⟨d,init,h,mem⟩ := openPass_spec back one dest dim len base sep room
  have mat : COO.Arrays d (rows p n) (cols p n) (vals p n) (entries l) :=
    ⟨fun i => (congrFun mem _).trans (table.row i),
      fun i => (congrFun mem _).trans (table.col i),
      fun i => (congrFun mem _).trans (table.weight i)⟩
  have rhs : Holds d r x := fun i => (congrFun mem _).trans (vec i)
  have a : rows p n+l.length ≤ r := by unfold vals cols at sep; omega
  have b : cols p n+l.length ≤ r := by unfold vals at sep; omega
  cases back
  · obtain ⟨t,pass,_,out,_,frame⟩ := forward l h mat rhs a b sep room
    exact ⟨_,init.seq pass,out,fun j hj => (frame j hj).trans (congrFun mem j)⟩
  obtain ⟨t,pass,_,out,_,frame⟩ := backward l h mat rhs a b sep room
  exact ⟨_,init.seq pass,out,fun j hj => (frame j hj).trans (congrFun mem j)⟩

end GraphAlgorithms.Schur.Machine
