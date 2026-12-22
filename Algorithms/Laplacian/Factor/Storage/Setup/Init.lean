import Algorithms.Laplacian.Factor.Storage.Setup.Seed
import Algorithms.Laplacian.Factor.Storage.Setup.Populate

namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {w n m M r N p : ℕ} {s t : D} {x : Arena (n+1) M} {H : Bag (n+1)}
  {G : Graph n m} {d : Vec n} {supply : Supply (n+1) M}

def seed : Block := .seq reset label

theorem seed_with {source : D → Prop} (h : Header x s)
    (keepTape : ∀ t : D, (∀ j, j < x.pool → t.mem j = s.mem j) → source t)
    (rows : Rows ((n+1)*M) x.rows H s) (flags : Marked (N := n+1) ∅ x.flags s)
    (cap : H.length ≤ M) (fit : x.high < 2^w) :
    ∃ t, Exec w seed s t (8+(1+(n*6+2))) ∧
      StateWith x source (Elim.active n) Fin.succ (initial H) ∅ H t ∧
      (∀ i, i < x.pool → t.mem i = s.mem i) := by
  have eq := x.layout
  obtain ⟨u,run,len,base,count,hu,mu⟩ := reset_spec h fit
  obtain ⟨t,more,k,pool,mt⟩ := label_spec ⟨hu.one,len⟩ base (by omega : x.pool+n < 2^w)
  have ht := hu.keep (t := t) (fun i hi => k i
    ((show ∀ i : Reg, HighReg i → Protected i by decide) i hi))
  have pre (i) (hi : i < x.pool) := (mt i (.inl hi)).trans (mu i (by omega))
  have space := Nat.le_mul_of_pos_left M (Nat.succ_pos n)
  have f : Packed (Elim.active n) (initial H) x.factor ((n+1)*M) t := by
    refine ⟨fun _ => le_rfl,fun _ _ => rfl,fun i hi => ?_,[],
      ⟨(mt _ (by omega)).trans count,⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,
        fun i => Fin.elim0 i⟩⟩,le_rfl,rfl⟩
    exact (hi (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).elim
  refine ⟨_,run.seq more,⟨ht,pool,rows.keep (cap.trans space) ?_,?_,f,keepTape _ pre,
    ?_,by simp,by simp [Elim.active],?_,?_⟩,pre⟩
  · intro i lo hi
    exact (mt i (by omega)).trans (mu i (by omega))
  · intro i
    exact (mt _ (by omega)).trans ((mu _ (by omega)).trans (flags i))
  · exact List.filter_eq_self.mpr (fun e _ => by simp [keep])
  · rw [Nat.succ_mul]; omega
  simp [initial,Nat.succ_mul]

theorem seed_spec (h : Header x s) (tape : Loaded x supply s)
    (rows : Rows ((n+1)*M) x.rows H s) (flags : Marked (N := n+1) ∅ x.flags s)
    (cap : H.length ≤ M) (fit : x.high < 2^w) :
    ∃ t, Exec w seed s t (8+(1+(n*6+2))) ∧
      State x supply (Elim.active n) Fin.succ (initial H) ∅ H t ∧
      (∀ i, i < x.pool → t.mem i = s.mem i) :=
  seed_with (source := Loaded x supply) h (fun _ mem => tape.keep mem) rows flags cap fit

def clear : Block :=
  .seq (.op (.copy 13 2)) <| .seq (.op (.alu .wordAdd 2 ![23,23])) <|
  .seq clearRows (.op (.copy 2 13))

theorem clearAt_spec {B : ℕ} (h : Bounds s m) (dim : s.regs 23 = .inl N)
    (base : s.regs 4 = .inl p) (len : m < 2^w) (fit : p+N+N < 2^w) :
    ∃ t, Exec w clear s t (1+(1+(1+((N+N)*6+2)+1))) ∧
      Marked (N := N) ∅ p t ∧ Rows B (p+N) ([] : Bag N) t ∧
      (∀ j, Retain j → t.regs j = s.regs j) ∧ Outside s t p (N+N) := by
  let u := (s.set 13 (.inl m)).set 2 (.inl (N+(N)))
  have copy := exec_copy (dst := 13) h.len len
  have add := exec_wordAdd (x := s.set 13 (.inl m)) (a := 23) (b := 23)
    (dst := 2) (u := N) (v := N) dim dim (by omega : N+(N) < 2^w)
  obtain ⟨y,run,k,marked,rows,mem⟩ := clearRows_spec (s := u) ⟨h.one,rfl⟩ base
    (by omega : p+(N)+(N) < 2^w)
  have back := exec_copy (dst := 2) ((k 13 (by decide)).trans
    (rfl : u.regs 13 = .inl m)) len
  let t := y.set 2 (.inl m)
  have regs (j) (hj : Retain j) : t.regs j = s.regs j := by
    by_cases e : j = 2
    · subst j; exact h.len.symm
    have safe : ∀ j : Reg, Retain j → Protected j ∧ j ≠ 13 := by decide
    change (y.set 2 (.inl m)).regs j = _
    simp [Data.set,e,k _ (safe j hj).1,u,(safe j hj).2]
  refine ⟨_,copy.seq (add.seq (run.seq back)),marked,fun i => ⟨rows i,?_⟩,regs,mem⟩
  simp [star]

theorem clear_spec (h : GroundData G d r ((n+1)*M) x.rows s)
    (sep : COO.width m+n ≤ x.flags) (base : s.regs 4 = .inl x.flags) (fit : x.high < 2^w) :
    ∃ t, Exec w clear s t (1+(1+(1+((n+1+(n+1))*6+2)+1))) ∧
      GroundData G d r ((n+1)*M) x.rows t ∧ Marked (N := n+1) ∅ x.flags t ∧
      Rows ((n+1)*M) x.rows ([] : Bag (n+1)) t ∧
      (∀ j, HighReg j → t.regs j = s.regs j) ∧ Outside s t x.flags (n+1+(n+1)) := by
  have eq := x.layout
  have len : m+n < 2^w := by
    have space := h.space
    unfold COO.width COO.height COO.weights COO.columns at space
    omega
  obtain ⟨t,run,flags,empty,regs,mem⟩ := clearAt_spec (B := (n+1)*M) ⟨h.one,h.len⟩ h.dim
    base len (by omega)
  exact ⟨_,run,h.keep regs mem sep,flags,empty,
    fun j hj => regs j ((show ∀ j : Reg, HighReg j → Retain j by decide) j hj),mem⟩

end
end GraphAlgorithms.Elim.Incidence.Machine
