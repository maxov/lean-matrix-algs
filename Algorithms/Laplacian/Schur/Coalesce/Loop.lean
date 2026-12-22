import Algorithms.Laplacian.Schur.Coalesce.Step

namespace GraphAlgorithms.Coalesce
open MatrixAlgorithms MatrixAlgorithms.Kernel GraphAlgorithms.Elim
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {w n m r c v p q : ℕ} {s t : D} {G : Graph n m}

variable {a : Vec (n*n)}

def reserve : Block :=
  .seq (.op (.copy 2 14)) <| .seq (.op (.copy 18 13)) <|
  .seq (.op (.alu .wordAdd 12 ![13,1])) <|
  .seq (.op (.alu .wordAdd 13 ![12,2])) <| .seq (.op (.alu .wordAdd 13 ![13,1])) <|
  .seq (.op (.alu .wordAdd 20 ![13,2])) <| .seq (.op (.alu .wordAdd 20 ![20,1])) <|
  .seq (.op (.const 19 (.rational 0))) <| .seq (.op (.const 16 (.word 0))) (.op (.const 3 (.word 0)))

theorem reserve_spec (h : Total p n s) (fit : limit (p+n*n) (n*n) < 2^w) :
    ∃ t, Exec w reserve s t 10 ∧ Slots n (p+n*n) t ∧ t.regs 3 = .inl 0 ∧
      Stored (n := n) (p+n*n) [] t ∧ t.mem = s.mem := by
  let B := n*n
  let q := p+B
  have eq : cols q B = q+1+B+1 ∧ vals q B = cols q B+B+1 ∧ limit q B = vals q B+B :=
    ⟨rfl,rfl,rfl⟩
  change limit q B < 2^w at fit
  refine ⟨_,thenDo 9 (exec_copy h.size (by omega)) <|
    thenDo 8 (exec_copy (n := q) (by exact h.stop) (by omega)) <|
    thenDo 7 (exec_wordAdd (u := q) (v := 1) (by exact h.stop) (by exact h.one) (by omega)) <|
    thenDo 6 (exec_wordAdd (u := q+1) (v := B) rfl rfl (by omega)) <|
    thenDo 5 (exec_wordAdd (u := q+1+B) (v := 1) rfl (by exact h.one) (by omega)) <|
    thenDo 4 (exec_wordAdd (u := cols q B) (v := B) rfl rfl (by omega)) <|
    thenDo 3 (exec_wordAdd (u := cols q B+B) (v := 1) rfl (by exact h.one) (by omega)) <|
    thenDo 2 exec_zero <| thenDo 1 (exec_word (Nat.two_pow_pos w)) (exec_word (Nat.two_pow_pos w)),
    ⟨⟨h.one,rfl⟩,by rw [Nat.add_sub_cancel]; exact h.start,rfl,rfl,h.dim,rfl,rfl,rfl⟩,
    rfl,⟨rfl,⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩,rfl⟩

def collect : Block := .seq reserve (.loop (belowLength 3 2) step)

theorem collect_spec (h : Total p n s) (data : Holds s p a) (wide : n < 2^w)
    (fit : limit (p+n*n) (n*n) < 2^w) :
    ∃ t, ExecWithin w collect s t (10+(n*n*16+2)) ∧ Slots n (p+n*n) t ∧
      Stored (p+n*n) (edges a) t ∧ (∀ j, j < p+n*n → t.mem j = s.mem j) := by
  let q := p+n*n
  let L := List.finRange (n*n)
  let seen (i : ℕ) := (L.take i).flatMap (emit a)
  let I (i : ℕ) (t : D) := t.regs 3 = .inl i ∧ Slots n q t ∧ Stored q (seen i) t ∧
    (seen i).length ≤ i ∧ ∀ j, j < q → t.mem j = s.mem j
  obtain ⟨d,init,hd,idx,old,mem⟩ := reserve_spec h fit
  have start : I 0 d := ⟨idx,hd,old,by simp [seen],fun j _ => congrFun mem j⟩
  have run (i t) (z : I i t) (hi : i < n*n) :
      ∃ u, ExecWithin w step t u (4+(9+1)) ∧ I (i+1) u := by
    obtain ⟨cur,slots,stored,size,tot⟩ := z
    let j : Fin (n*n) := ⟨i,hi⟩
    have eq : seen (i+1) = seen i ++ emit a j := by
      have lt : i < L.length := by simpa [L]
      have e : L[i] = j := Fin.ext (by simp [L,j])
      simp [seen,List.take_succ_eq_append_getElem lt,e]
    have data' : Holds t (q-n*n) a := by
      rw [show q-n*n = p by unfold q; omega]
      exact fun k => (tot _ (by unfold q; omega)).trans (data k)
    obtain ⟨u,run,out,next,kept,low⟩ :=
      step_spec slots stored j cur data' size wide (Nat.le_add_left _ _) fit
    refine ⟨_,run,next,kept,eq.symm ▸ out,?_,fun k hk => (low k hk).trans (tot k hk)⟩
    rw [eq,List.length_append]
    apply Nat.add_le_add size
    unfold emit
    split <;> simp
  have bound : n*n < 2^w := by unfold limit vals cols at fit; omega
  obtain ⟨t,loop,_,ht,out,_,rest⟩ := scan 3 2 bound I (fun _ _ z => ⟨z.1,z.2.1.len⟩) start run
  have full : seen (n*n) = edges a := by
    unfold seen
    rw [List.take_of_length_le (by simp [L])]
    rfl
  exact ⟨_,init.within.seq loop,ht,full ▸ out,rest⟩

end
end GraphAlgorithms.Coalesce
