import Applications.Cut.Uniform.SparseTests.Owners.Read

namespace UniformCut.SparseTests.Owners
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {n m q k w b : ℕ} {s t : D} {src dst : Fin m → Fin n}
    {f : Fin k → Fin n → Option (Fin q)}

def decode : Block :=
  .seq (.op (.alu .wordDiv 15 ![3,19])) (.op (.alu .wordMod 21 ![3,19]))

def step : Block := .seq decode <| .seq select (.op (.alu .wordAdd 3 ![3,1]))

theorem step_spec {l : Pairs m q} (h : Slots n m k q s) (g : DataAt src dst f s)
    (old : Stored n k l s) (i : Fin (m*(k+1))) (idx : s.regs 3 = .inl i.val)
    (cap : l.length ≤ 2*i.val) (space : Space n m k q w) :
    ∃ t, ExecWithin w step s t 32 ∧ t.regs 3 = .inl (i.val+1) ∧ Slots n m k q t ∧
      DataAt src dst f t ∧ Stored n k (l++event src dst f i) t ∧
      ∀ j, limit n m k ≤ j → t.mem j = s.mem j := by
  have room := space.room
  unfold limit capacity at room
  have lt : i.val < 2^w := by omega
  have start : ∃ d, Exec w decode s d 2 ∧ d.regs 15 = .inl i.divNat.val ∧
      d.regs 21 = .inl i.modNat.val :=
    ⟨_,thenDo 1 (exec_wordDiv idx h.width lt space.width (by omega))
      (exec_wordMod (i := i.val) (j := k+1) (by exact idx) (by exact h.width) lt space.width
        (by omega)),rfl,rfl⟩
  obtain ⟨d,init,a,b⟩ := start
  have fr := Frame.scratch init.within {15,21} (by decide)
  have fixed (j) (hj : Live j) := fr.reg j (by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl) <;> revert hj <;> decide)
  obtain ⟨t,run,out,ptr,data,cur,mem⟩ := select_spec (h.keep fixed)
    (g.keep (fun _ _ => fr.mem _ (by simp))) (old.keep (fr.reg 16 (by decide)) fr.mem_eq)
    a i.modNat b (by unfold capacity; omega) space
  have next := exec_wordAdd (dst := 3) (cur.trans ((fixed 3 (by decide)).trans idx)) ptr.one
    (by omega : i.val+1 < 2^w)
  refine ⟨_,init.within.seq (run.seq next.within),rfl,?_,data.keep (fun _ _ => rfl),out.keep rfl rfl,
    fun j hj => (mem j hj).trans (fr.mem _ (by simp))⟩
  exact ⟨⟨ptr.one,ptr.len⟩,ptr.zero,ptr.src,ptr.dst,ptr.table,ptr.dim,ptr.row,ptr.col,ptr.edges,ptr.tests,ptr.out,ptr.width⟩

def collect : Block := .seq setup (.loop (belowLength 3 2) step)

theorem collect_spec (zero : s.regs 0 = .inl 0)
    (h : OutputsSlice s.mem 0 (enc.encode ⟨n,m,k,q,src,dst,f⟩)) (space : Space n m k q w) :
    let l := entries (List.finRange m) src dst (List.finRange k) f
    ∃ t, ExecWithin w collect s t (24+(m*(k+1)*34+2)) ∧ Slots n m k q t ∧
      Stored n k l t ∧ l.length ≤ capacity m k ∧ DataAt src dst f t ∧
      ∀ j, limit n m k ≤ j → t.mem j = s.mem j := by
  let L := List.finRange (m*(k+1))
  let seen (i : ℕ) := (L.take i).flatMap (event src dst f)
  let I (i : ℕ) (t : D) := t.regs 3 = .inl i ∧ Slots n m k q t ∧ DataAt src dst f t ∧
    Stored n k (seen i) t ∧ (seen i).length ≤ 2*i ∧ ∀ j, limit n m k ≤ j → t.mem j = s.mem j
  obtain ⟨d,beginRun,ptr,g,idx,len⟩ := setup_spec (src := src) (dst := dst) (f := f) zero h space
  have base : I 0 d := by
    simp only [I,seen,List.take_zero,List.flatMap_nil]
    exact ⟨idx,ptr,g,⟨len,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,le_rfl,
      fun j _ => congrFun (Frame.scratch beginRun.within Set.univ (by decide)).mem_eq j⟩
  have next (i t) (hi : I i t) (lt : i < m*(k+1)) :
      ∃ u, ExecWithin w step t u 32 ∧ I (i+1) u := by
    let j : Fin (m*(k+1)) := ⟨i,lt⟩
    have eq : seen (i+1) = seen i ++ event src dst f j := by
      have a : i < L.length := by simpa [L]
      have b : L[i] = j := Fin.ext (by simp [L,j])
      simp [seen,List.take_succ_eq_append_getElem a,b]
    obtain ⟨cur,args,mat,old,cap,rest⟩ := hi
    obtain ⟨u,run,val,live,data,out,mem⟩ := step_spec args mat old j cur cap space
    refine ⟨_,run,val,live,data,eq.symm ▸ out,?_,fun a ha => (mem a ha).trans (rest a ha)⟩
    rw [eq,List.length_append,mul_add,mul_one]
    apply Nat.add_le_add cap
    unfold event atLevel
    cases j.modNat using Fin.cases with
    | zero => simp
    | succ a => simpa using emit_bound (f a (src j.divNat)) (f a (dst j.divNat))
  have fit : m*(k+1) < 2^w := by have := space.room; unfold limit capacity at this; omega
  obtain ⟨t,run,_,slots,mat,out,cap,rest⟩ := scan 3 2 fit I
    (fun _ _ h => ⟨h.1,h.2.1.len⟩) base next
  have same : seen (m*(k+1)) = entries (List.finRange m) src dst (List.finRange k) f := by
    unfold seen
    rw [List.take_of_length_le (by simp [L])]
    exact ordered
  rw [same] at out cap
  exact ⟨_,beginRun.within.seq run,slots,out,cap,mat,rest⟩

end
end UniformCut.SparseTests.Owners
