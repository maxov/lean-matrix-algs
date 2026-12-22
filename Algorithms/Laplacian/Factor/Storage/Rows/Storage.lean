import Algorithms.Laplacian.Elimination.Theory.Incidence.History
import Algorithms.Matrix.Vector.Update

/-! Append-only incidence storage. Each of N rows has capacity B. Record i
of vertex x uses offset x + N*i in separate label and conductance arrays.
Only row lengths need initialization. -/
namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {N B p w : ℕ} {s t : D} {H : Bag N} {x y : Fin N}

abbrev ids (p N : ℕ) := p+N
abbrev values (p N B : ℕ) := ids p N+N*B
abbrev stop (p N B : ℕ) := values p N B+N*B

structure Pointers (N B p : ℕ) (s : D) : Prop where
  one : s.regs 1 = .inl 1
  lengths : s.regs 20 = .inl p
  labels : s.regs 21 = .inl (ids p N)
  weights : s.regs 22 = .inl (values p N B)
  dim : s.regs 23 = .inl N

structure Row (B p : ℕ) (x : Fin N) (l : Bag N) (s : D) : Prop where
  len : s.mem (p+x.val) = .inl l.length
  cells : ∀ i (hi : i < l.length),
    s.mem (ids p N+addr x i) = .inl (other x l[i]).val ∧
    s.mem (values p N B+addr x i) = .inr l[i].w

def Rows (B p : ℕ) (H : Bag N) (s : D) := ∀ x : Fin N, Row B p x (star H x) s

theorem below (x : Fin N) {i : ℕ} (hi : i < B) : addr x i < N*B := by
  have := Nat.mul_le_mul_left N (show i+1 ≤ B from hi)
  rw [Nat.mul_succ] at this
  unfold addr
  omega

theorem count_le (H : Bag N) (x : Fin N) : (star H x).length ≤ H.length :=
  List.length_filter_le _ _

theorem Rows.keep (rows : Rows B p H s) (cap : H.length ≤ B)
    (save : ∀ j, p ≤ j → j < stop p N B → t.mem j = s.mem j) : Rows B p H t := by
  intro x
  unfold stop values ids at save
  refine ⟨(save _ (by omega) (by omega)).trans (rows x).len,?_⟩
  intro i hi
  have lt := below x (hi.trans_le ((count_le H x).trans cap))
  obtain ⟨l,r⟩ := (rows x).cells i hi
  unfold values ids at *
  exact ⟨(save _ (by omega) (by omega)).trans l,(save _ (by omega) (by omega)).trans r⟩

abbrev Scratch : Set Reg := {11,12,13}

def deposit (src dst : Reg) : Block :=
  .seq (loadAt 11 13 20 src) <|
  .seq (.op (.alu .wordMul 12 ![23,11])) <|
  .seq (.op (.alu .wordAdd 12 ![src,12])) <|
  .seq (storeAt dst 13 21 12) <|
  .seq (storeAt 10 13 22 12) <|
  .seq (.op (.alu .wordAdd 11 ![11,1])) (storeAt 11 13 20 src)

def points (p B : ℕ) (x : Fin N) (i : ℕ) : Set ℕ :=
  {p+x.val,ids p N+addr x i,values p N B+addr x i}

theorem deposit_spec {src dst : Reg} {l : Bag N} {e : Edge N}
    (ptr : Pointers N B p s) (row : Row B p x l s) (cap : l.length < B)
    (fit : stop p N B < 2^w) (hx : s.regs src = .inl x.val)
    (hy : s.regs dst = .inl (other x e).val) (hw : s.regs 10 = .inr e.w)
    (a : src ∉ Scratch) (b : dst ∉ Scratch) :
    ∃ t, Exec w (deposit src dst) s t 11 ∧ Row B p x (l++[e]) t ∧
      Frame (M := real) Scratch (points p B x l.length) s t := by
  have lt := below x cap
  have hb : B ≤ N*B := Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt x.isLt)
  have num : addr x l.length = x.val+N*l.length := rfl
  have endAddr : stop p N B = values p N B+N*B := rfl
  have midAddr : values p N B = ids p N+N*B := rfl
  have startAddr : ids p N = p+N := rfl
  have lo : p+x.val < ids p N := by omega
  have mid : ids p N+addr x l.length < values p N B := by omega
  have hi : values p N B+addr x l.length < stop p N B := by omega
  simp only [Scratch,Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at a b
  obtain ⟨a₁,a₂,a₃⟩ := a
  obtain ⟨b₁,b₂,b₃⟩ := b
  refine ⟨_,thenDo 9 (exec_loadWordAt ptr.lengths hx (by omega) (by omega) row.len) <|
    thenDo 8 (exec_wordMul (i := N) (j := l.length) (by exact ptr.dim) rfl
      (by omega) (by omega) (by omega)) <|
    thenDo 7 (exec_wordAdd (u := x.val) (v := N*l.length)
      (by simp [Data.set,a₁,a₂,a₃,hx]) rfl (by omega)) <|
    thenDo 5 (exec_storeWordAt (a := ids p N) (i := addr x l.length) (j := (other x e).val)
      (by exact ptr.labels) rfl (by omega) b₃ (by simp [Data.set,b₁,b₂,b₃,hy]) (by omega)) <|
    thenDo 3 (exec_storeFieldAt (a := values p N B) (i := addr x l.length) (x := e.w)
      (by exact ptr.weights) rfl (by omega) (by decide) (by exact hw)) <|
    thenDo 2 (exec_wordAdd (u := l.length) (v := 1) rfl (by exact ptr.one) (by omega))
      (exec_storeWordAt (a := p) (i := x.val) (j := l.length+1) (by exact ptr.lengths)
        (by simp [Data.set,Data.write,a₁,a₂,a₃,hx]) (by omega) (by decide) rfl (by omega)),
    ⟨?_,?_⟩,?_,?_⟩
  · simp [Data.write,Data.set]
  · intro i hi'
    simp only [List.length_append,List.length_singleton] at hi'
    by_cases old : i < l.length
    · obtain ⟨l₁,l₂⟩ := row.cells i old
      have lt' := below x (old.trans cap)
      have ne : addr x i ≠ addr x l.length := fun eq => old.ne (addr_unique _ _ _ _ eq).2
      simp only [Data.write,Data.set,List.getElem_append_left old,Function.update_apply]
      split_ifs <;> first | omega | exact ⟨l₁,l₂⟩
    have eq : i = l.length := by omega
    subst i
    simp only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero,Data.write,
      Data.set,Function.update_apply]
    split_ifs <;> first | omega | exact ⟨rfl,rfl⟩
  · intro j hj
    simp only [Scratch,Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hj
    simp [Data.set,Data.write,hj.1,hj.2.1,hj.2.2]
  intro i hi'
  simp only [points,Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hi'
  simp [Data.write,Data.set,hi'.1,hi'.2.1,hi'.2.2]

end
end GraphAlgorithms.Elim.Incidence.Machine
