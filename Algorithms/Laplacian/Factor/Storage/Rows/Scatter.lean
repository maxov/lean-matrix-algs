import Algorithms.Laplacian.Factor.Storage.Rows.Append
import Algorithms.Graph.Incidence.Layout

/-! Scatter a freshly emitted clique into the append-only incidence rows. -/
namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section
variable {N B p w m r c v : ℕ} {s t : D} {H : Bag N}

def read : Block :=
  .seq (loadAt 8 14 6 3) <| .seq (loadAt 9 14 4 3) (loadAt 10 14 7 3)

def scatter : Block :=
  .seq (.op (.const 3 (.word 0))) <|
  .loop (belowLength 3 2) <|
  .seq read (.seq append (.op (.alu .wordAdd 3 ![3,1])))

abbrev Stable (j : Reg) := j ≠ 3 ∧ (j.val < 8 ∨ 15 ≤ j.val)
def Kept (s t : D) := ∀ j, Stable j → t.regs j = s.regs j

theorem Pointers.of_kept (h : Pointers N B p s) (f : Kept s t) : Pointers N B p t :=
  ⟨(f 1 (by decide)).trans h.one,(f 20 (by decide)).trans h.lengths,
    (f 21 (by decide)).trans h.labels,(f 22 (by decide)).trans h.weights,
    (f 23 (by decide)).trans h.dim⟩

theorem read_spec {e : Edge N} {i : ℕ} (left : s.regs 6 = .inl r) (right : s.regs 4 = .inl c)
    (value : s.regs 7 = .inl v) (idx : s.regs 3 = .inl i)
    (a : s.mem (r+i) = .inl e.a.val) (b : s.mem (c+i) = .inl e.b.val)
    (wt : s.mem (v+i) = .inr e.w) (hr : r+i < 2^w) (hc : c+i < 2^w)
    (hv : v+i < 2^w) (wide : N ≤ 2^w) :
    ∃ t, Exec w read s t 6 ∧ EdgeRegs e t ∧ Kept s t ∧ t.regs 3 = .inl i ∧ t.mem = s.mem := by
  refine ⟨_,thenDo 4 (exec_loadWordAt left idx hr (e.a.isLt.trans_le wide) a) <|
    thenDo 2 (exec_loadWordAt (a := c) (i := i) (by exact right) (by exact idx) hc
      (e.b.isLt.trans_le wide) b)
      (exec_loadFieldAt (a := v) (i := i) (by exact value) (by exact idx) hv wt),
    ⟨rfl,rfl,rfl⟩,?_,idx,rfl⟩
  intro j hj
  have diff : ∀ j : Reg, Stable j → j ≠ 8 ∧ j ≠ 9 ∧ j ≠ 10 ∧ j ≠ 14 := by decide
  obtain ⟨n8,n9,n10,n14⟩ := diff j hj
  simp [Data.set,n8,n9,n10,n14]

def coords (E : Fin m → Edge N) : COO N N m :=
  ⟨fun i => (E i).a,fun i => (E i).b,fun i => (E i).w⟩

theorem scatter_spec {E : Fin m → Edge N} (ptr : Pointers N B p s) (rows : Rows B p H s)
    (len : s.regs 2 = .inl m) (left : s.regs 6 = .inl r) (right : s.regs 4 = .inl c)
    (value : s.regs 7 = .inl v) (data : COO.Arrays s r c v (coords E))
    (cap : H.length+m ≤ B) (sep : stop p N B ≤ r) (hr : r+m ≤ c) (hc : c+m ≤ v)
    (fit : v+m < 2^w) :
    ∃ t, ExecWithin w scatter s t (33*m+3) ∧ Rows B p (H ++ List.ofFn E) t ∧
      Kept s t ∧ Outside s t p (stop p N B-p) := by
  let L := List.ofFn E
  have size : L.length = m := List.length_ofFn
  have floor : p+N ≤ stop p N B := by unfold stop values ids; omega
  let I (i : ℕ) (d : D) := Kept s d ∧ d.regs 3 = .inl i ∧
    Rows B p (H ++ L.take i) d ∧ Outside s d p (stop p N B-p)
  have init : I 0 (s.set 3 (.inl 0)) := by
    refine ⟨fun j hj => Function.update_of_ne hj.1 _ _,rfl,?_,fun _ _ => rfl⟩
    rw [List.take_zero,List.append_nil]
    exact fun x => ⟨(rows x).len,(rows x).cells⟩
  let body : Block := .seq read (.seq append (.op (.alu .wordAdd 3 ![3,1])))
  have step (i d) (h : I i d) (hi : i < m) :
      ∃ t, ExecWithin w body d t 31 ∧ I (i+1) t := by
    obtain ⟨keep,idx,old,rest⟩ := h
    let j : Fin m := ⟨i,hi⟩
    obtain ⟨y,get,edge,ke,cur,mem⟩ := read_spec (e := E j)
      ((keep 6 (by decide)).trans left) ((keep 4 (by decide)).trans right)
      ((keep 7 (by decide)).trans value) idx ((rest _ (by omega)).trans (data.row j))
      ((rest _ (by omega)).trans (data.col j)) ((rest _ (by omega)).trans (data.weight j))
      (by omega : r+i < 2^w) (by omega) (by omega) (by omega)
    have ky : Kept s y := fun l hl => (ke l hl).trans (keep l hl)
    have space : (H ++ L.take i).length < B := by
      rw [List.length_append,List.length_take,size]
      omega
    obtain ⟨z,add,new,kz,mz⟩ := append_spec (ptr.of_kept ky)
      (old.keep space.le (fun a _ _ => congrFun mem a)) edge space (by omega : stop p N B < 2^w)
    have tick := exec_wordAdd (dst := 3) ((kz 3 (by decide)).trans cur)
      ((kz 1 (by decide)).trans ((ky 1 (by decide)).trans ptr.one)) (by omega : i+1 < 2^w)
    refine ⟨_,get.within.seq (add.seq tick.within),?_,rfl,?_,?_⟩
    · intro l hl
      have safe : ∀ l : Reg, Stable l → l ∉ Scratch := by decide
      exact (Function.update_of_ne hl.1 _ _).trans ((kz l (safe l hl)).trans (ky l hl))
    · rw [List.take_succ_eq_append_getElem (show i < L.length by omega),← List.append_assoc,
        show L[i] = E j from List.getElem_ofFn _]
      exact fun x => ⟨(new x).len,(new x).cells⟩
    intro l hl
    exact (mz l hl).trans ((congrFun mem l).trans (rest l hl))
  obtain ⟨t,loop,keep,_,out,mem⟩ := scan 3 2 (by omega : m < 2^w) I
    (fun _ _ h => ⟨h.2.1,(h.1 2 (by decide)).trans len⟩) init step
  rw [List.take_of_length_le size.le] at out
  rw [show 33*m+3 = 1+(m*(31+2)+2) by omega]
  exact ⟨_,(exec_word (Nat.two_pow_pos w)).within.seq loop,out,keep,mem⟩

end
end GraphAlgorithms.Elim.Incidence.Machine
