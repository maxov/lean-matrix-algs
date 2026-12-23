import Algorithms.Laplacian.Schur.Machine.Columns
import Algorithms.Matrix.RowMajor.Transpose

/-!
# One step of the return pass

The child finishes with two contiguous dense matrices, its input and
the preconditioner. Read the three words immediately before its input.
These locate the parent and recover the edit count. Assemble columns,
transpose them into the former pivot table, and restore the parent
pointers. The original parent input is never touched.
-/
noncomputable section
namespace GraphAlgorithms.Schur.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
variable {n w p a z : ℕ} {s t : D} {A : Mat n}

private def childPointers : Block :=
  .seq (.op (.copy 4 6)) <| .seq (.op (.copy 19 6)) <|
  .seq (.op (.alu .wordAdd 20 ![6,2])) (.op (.alu .wordAdd 22 ![20,2]))

private def parentPointers : Block :=
  .seq (.op (.alu .wordMul 2 ![18,18])) <| .seq (.op (.alu .wordAdd 23 ![21,2])) <|
  .seq (.op (.alu .wordAdd 23 ![23,2])) <| .seq (.op (.alu .wordAdd 23 ![23,18])) <|
  .seq (.op (.alu .wordAdd 23 ![23,1])) (.op (.const 17 (.word 0)))

def openParent : Block :=
  .seq childPointers <| .seq (Record.pop 4 1 [16,21,18]) parentPointers

private theorem layout (p n : ℕ) :
    p+n*n ≤ rows p n ∧ rows p n ≤ limit p n ∧
      limit p n < child p n ∧ child p n ≤ childEnd p n ∧
      childEnd p n ≤ tableBase p n ∧ tableBase p n+n*n ≤ tableEnd p n := by
  simp only [tableEnd,tableBase,childEnd,child,limit,vals,cols,rows,finish,column,tmp]
  omega

theorem openParent_spec (h : Base (n/2) (child p n) s) (memory : Stored p A s)
    (room : tableEnd p n < 2^w) :
    ∃ t, Exec w openParent s t 16 ∧ Pointers n p (tableBase p n) (editCount A) t ∧
      t.regs 17 = .inl 0 ∧ t.regs 0 = s.regs 0 ∧ t.regs 15 = s.regs 15 ∧ t.mem = s.mem := by
  obtain ⟨e1,e2,e3,e4,e5,e6⟩ := layout p n
  have cap : child p n < 2^w := by omega
  have fit := (Nat.le_mul_self n).trans_lt (show n*n < 2^w from by omega)
  have fine : tableBase p n < 2^w := by omega
  let d := (((s.set 4 (.inl (child p n))).set 19 (.inl (child p n))).set 20
    (.inl (childEnd p n))).set 22 (.inl (tableBase p n))
  have start : Exec w childPointers s d 4 := by
    unfold childPointers
    exact thenDo 3 (exec_copy h.src cap) <| thenDo 2 (exec_copy (n := child p n)
      (by exact h.src) cap) <| thenDo 1 (exec_wordAdd (u := child p n) (v := n/2*(n/2))
        (by exact h.src) (by exact h.len) (e5.trans_lt fine))
      (exec_wordAdd (u := childEnd p n) (v := n/2*(n/2)) rfl (by exact h.len) fine)
  have valid : Record.Valid w (header p n (editCount A)) := by
    have zfit : editCount A < 2^w := (edits_fit A).trans_lt (by omega)
    simp [Record.Valid,header,admissible,zfit,fit,show p < 2^w from by omega]
  obtain ⟨e,read,_,regs,keep,mem⟩ := Record.pop_spec (s := d) (ptr := 4) (one := 1)
    (p := limit p n) (vs := header p n (editCount A)) [16,21,18] rfl h.one (by decide) (by decide) (by decide) (by decide)
    cap rfl (memory.info.frame (fun _ _ _ => rfl)) valid
  simp only [List.map_cons,List.map_nil,List.cons.injEq,header,and_true] at regs
  obtain ⟨len,src,dim⟩ := regs
  have one := (keep 1 (by decide) (by decide)).trans h.one
  have addr : p+n*n+n*n+n+1 = rows p n := rfl
  have set : ∃ t, Exec w parentPointers e t 6 ∧ t.regs 23 = .inl (rows p n) ∧
      t.regs 17 = .inl 0 := by
    unfold parentPointers
    refine ⟨_,thenDo 5 (exec_wordMul dim dim fit fit (by omega)) <|
      thenDo 4 (exec_wordAdd (u := p) (v := n*n) (by exact src) rfl (by omega)) <|
      thenDo 3 (exec_wordAdd (u := p+n*n) (v := n*n) rfl rfl (by omega)) <|
      thenDo 2 (exec_wordAdd (u := p+n*n+n*n) (v := n) rfl (by exact dim) (by omega)) <|
      thenDo 1 (exec_wordAdd (u := p+n*n+n*n+n) (v := 1) rfl (by exact one) (by omega))
        (exec_word (Nat.two_pow_pos w)),rfl,rfl⟩
  obtain ⟨t,go,array,idx⟩ := set
  have frame := Frame.scratch go.within {2,17,23} (by decide)
  have stable (j : Reg) (hj : j ∉ ({2,17,23} : Set Reg)) (ne : j ≠ 4)
      (free : j ∉ [16,21,18]) : t.regs j = d.regs j :=
    (frame.reg j hj).trans (keep j ne free)
  exact ⟨_,start.seq (read.seq go),
    ⟨(frame.reg 1 (by simp)).trans one,(frame.reg 16 (by simp)).trans len,
      (frame.reg 18 (by simp)).trans dim,stable 19 (by simp) (by decide) (by decide),
      stable 20 (by simp) (by decide) (by decide),(frame.reg 21 (by simp)).trans src,
      stable 22 (by simp) (by decide) (by decide),array⟩,idx,
    stable 0 (by simp) (by decide) (by decide),stable 15 (by simp) (by decide) (by decide),
    frame.mem_eq.trans mem⟩

private def resume : Block :=
  .seq (.op (.copy 4 21)) <| .seq (.op (.alu .wordMul 2 ![18,18])) <|
  .seq (.op (.alu .wordSub 5 ![22,2])) <| .seq (.op (.alu .wordSub 6 ![21,2])) <|
  .seq (.op (.copy 13 18)) (.op (.copy 14 18))

def saveInverse : Block := .seq resume (update Dense.transEntry)

theorem saveInverse_spec
    (h : Pointers n (tmp a n) (tableBase (tmp a n) n+n*n) z s)
    (data : Holds s (tableBase (tmp a n) n) (Dense.flat Aᵀ))
    (room : tableEnd (tmp a n) n < 2^w) :
    ∃ t, Exec w saveInverse s t (6+(1+(n*n*11+2))) ∧ Base n a t ∧
      Holds t (tmp a n) (Dense.flat A) ∧ t.regs 0 = s.regs 0 ∧ t.regs 15 = s.regs 15 ∧
      Outside s t (tmp a n) (n*n) := by
  obtain ⟨e1,e2,e3,e4,e5,e6⟩ := layout (tmp a n) n
  have tensor := e6.trans_lt room
  have sep : tmp a n+n*n ≤ tableBase (tmp a n) n := by omega
  have fit := (Nat.le_mul_self n).trans_lt (show n*n < 2^w from by omega)
  have off : a+n*n = tmp a n := rfl
  let q := tableBase (tmp a n) n
  let d := (((((s.set 4 (.inl (tmp a n))).set 2 (.inl (n*n))).set 5
    (.inl (q+n*n-n*n))).set 6 (.inl (a+n*n-n*n))).set 13 (.inl n)).set 14 (.inl n)
  have init : Exec w resume s d 6 := by
    unfold resume
    refine thenDo 5 (exec_copy h.src (by omega)) <|
      thenDo 4 (exec_wordMul (i := n) (j := n) (by exact h.dim) (by exact h.dim)
        fit fit (by omega)) <|
      thenDo 3 (exec_wordSub (i := q+n*n) (j := n*n) (by exact h.dest) rfl tensor
        (Nat.le_add_left ..)) <|
      thenDo 2 (exec_wordSub (i := a+n*n) (j := n*n) (by exact h.src) rfl (by omega)
        (Nat.le_add_left ..)) <|
      thenDo 1 (exec_copy (n := n) (by exact h.dim) fit)
        (exec_copy (n := n) (by exact h.dim) fit)
  have addr : d.regs 5 = .inl q := by simp [d,Data.set]
  have ptr : d.regs 6 = .inl a := by simp [d,Data.set]
  have header : Base n a d := ⟨⟨h.one,rfl⟩,ptr,rfl⟩
  obtain ⟨t,run,_,out,k,g⟩ := Dense.trans_disjoint (A := Aᵀ) header.toBounds header.dim
    (show d.regs 13 = .inl n from rfl) (show d.regs 4 = .inl (tmp a n) from rfl)
    addr fit fit (.inr sep) tensor.le (by omega : tmp a n+n*n < 2^w) data
  rw [Matrix.transpose_transpose] at out
  exact ⟨_,init.seq run,
    ⟨⟨(k 1 (by decide)).trans header.one,(k 2 (by decide)).trans header.len⟩,
      (k 6 (by decide)).trans ptr,(k 14 (by decide)).trans header.dim⟩,out,
    (k 0 (by decide)).trans rfl,(k 15 (by decide)).trans rfl,g⟩

def popLevel : Block := .seq openParent <| .seq buildColumns saveInverse

def popTime (n z : ℕ) := 16+((n*(makeTime n z+2+2)+2)+(6+(1+(n*n*11+2))))

theorem tableEnd_le (many : 2 ≤ n) : tableEnd (tmp a n) n ≤ stackEnd a n := by
  have eq : child (tmp a n) n = a+6*(n*n)+2*n+7 := nextBase_eq a n
  have sq := Nat.mul_le_mul (show 2*(n/2) ≤ n by omega) (show 2*(n/2) ≤ n by omega)
  rw [mul_mul_mul_comm] at sq
  have nn := Nat.mul_le_mul_right n many
  unfold stackEnd tableEnd tableBase childEnd
  omega

theorem popLevel_spec (many : 2 ≤ n) (h : Base (n/2) (nextBase a n) s)
    (memory : Resident (tmp a n) (modelAt A many) s) (room : stackEnd a n < 2^w) :
    ∃ t, ExecWithin w popLevel s t (popTime n (editCount (modelAt A many))) ∧
      Base n a t ∧ Holds t (tmp a n) (Dense.flat (Halving.dense A)) ∧
      t.regs 0 = s.regs 0 ∧ t.regs 15 = s.regs 15 ∧
      (∀ j, j < tmp a n ∨ stackEnd a n ≤ j → t.mem j = s.mem j) := by
  have cap := tableEnd_le (a := a) many
  obtain ⟨d,init,ptr,idx,z,b,mem⟩ := openParent_spec h memory.toStored (cap.trans_lt room)
  obtain ⟨e,go,data,last,z',b',frame⟩ := buildColumns_spec many
    (memory.keep (t := d) (fun _ _ => congrFun mem _)) ptr idx (cap.trans_lt room)
  obtain ⟨t,save,head,out,z'',b'',rest⟩ := saveInverse_spec last data (cap.trans_lt room)
  refine ⟨_,init.within.seq (go.seq save.within),head,out,z''.trans (z'.trans z),
    b''.trans (b'.trans b),?_⟩
  obtain ⟨u,v,y,l,c,e6⟩ := layout (tmp a n) n
  have pos := u.trans (v.trans (y.le.trans (l.trans c)))
  have high := pos.trans ((Nat.le_add_right ..).trans (e6.trans cap))
  intro j hj
  exact (rest j (hj.imp id (fun a => high.trans a))).trans
    ((frame j (hj.imp (fun b => b.trans_le ((Nat.le_add_right ..).trans pos))
      (fun a => cap.trans a))).trans (congrFun mem j))

end GraphAlgorithms.Schur.Machine
