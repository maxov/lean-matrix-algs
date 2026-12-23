import Applications.Cut.Nonuniform.Gram.Result

/-! From a raw rational matrix to its exact Gram coordinates in the
order used by the rounding code. Neither the rank nor the output size
is supplied with the input. -/
namespace SC.GramRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n m w i p j k t l : ℕ} {s a b : Scores.State} {A : Fin n → Fin n → ℚ}
    {x : Fin n} {q : ℚ} {v : Fin n → ℚ}

def program : Block := .seq init <| .seq allocate <| .seq loop finish

def budget (a : Input) := 9+(12+(a.n*(stageCost a.n (width a)+2)+2+7))
def size (a : Input) := a.n+width a
def answer (a : Input) := table (factor a.A)

def entry : Rep Q 28 Input := fun w a s =>
  s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 (encoding.encode a) ∧ top a.n (width a) < 2^w

theorem pc : program.size < 2^9 := by decide

theorem factor_eq (A : Fin n → Fin n → ℚ) :
    factor A = remaining (List.finRange n) A := by
  rw [factor,Fin.sort_univ]
  rfl

theorem run_spec (a : Input) (hc : Header s a.n 0) (data : TableAt s w a.A)
    (ptr : s.regs 8 = .inl (top a.n (width a))) (j : s.regs 9 = .inl 0)
    (room : top a.n (width a) < 2^w) :
    let F := factor a.A
    let p := top a.n (width a)-F.1*a.n
    ∃ d, ExecWithin w loop s d (a.n*(stageCost a.n (width a)+2)+2) ∧
      Header d a.n a.n ∧ d.regs 8 = .inl p ∧ d.regs 9 = .inl F.1 ∧ Stack d p F ∧
      floorPtr a.n (width a) ≤ p ∧ p+F.1*a.n = top a.n (width a) ∧
      F.1 < 2^w ∧ ∀ i, top a.n (width a) ≤ i → d.mem i = s.mem i := by
  rw [factor_eq]
  let F := remaining (List.finRange a.n) a.A
  have dim : F.1 ≤ 3*a.n*width a := by
    have e := Eliminate.eliminate_size (List.finRange a.n) (List.finRange a.n) a.A
    rw [List.length_finRange] at e
    exact e.trans (Nat.mul_le_mul_left _ a.bound)
  have space : floorPtr a.n (width a)+F.1*a.n ≤ top a.n (width a) :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ dim) _
  have fn : a.n < 2^w := by unfold top floorPtr scratch at room; omega
  have fm : F.1 < 2^w := by
    by_cases e : a.n = 0
    · have z : 3*a.n*width a = 0 := by rw [e]; simp
      rw [z] at dim
      omega
    · exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero e)).trans_lt (by omega)
  obtain ⟨d,run,hd,pd,jd,out,away⟩ := loop_spec (List.finRange a.n) hc
    data ptr j room rfl (by simp)
    (by unfold limit; omega) a.bound space (by rw [Nat.zero_add]; exact fm)
  rw [List.length_finRange] at run
  rw [Nat.zero_add] at jd
  exact ⟨_,run,hd,pd,jd,out,show floorPtr a.n (width a) ≤ top a.n (width a)-F.1*a.n by omega,
    show top a.n (width a)-F.1*a.n+F.1*a.n = top a.n (width a) by omega,fm,away⟩

theorem realizes : Realizes program entry (slice 8 (tableEnc ℚ)) answer budget
    (fun _ _ => True) := by
  rintro w a s ⟨zero,cells,room⟩
  obtain ⟨b,start,h,data,j,bits⟩ := init_spec a zero cells room
  obtain ⟨c,alloc,ptr,f⟩ := allocate_spec h bits room
  have hc := frozen alloc.within (by decide) h
  obtain ⟨d,run,hd,pd,jd,out,le,eq,fm,_⟩ := run_spec a hc (data.keep f.mem_eq) ptr
    ((f.reg 9 (by decide)).trans j) room
  have floor : 3 ≤ floorPtr a.n (width a) := by unfold floorPtr; omega
  have fn : a.n < 2^w := by unfold top floorPtr scratch at room; omega
  obtain ⟨e,write,result⟩ := finish_spec hd pd jd out (eq.trans_lt room) (floor.trans le) fn fm
  exact ⟨_,start.within.seq (alloc.within.seq (run.seq write.within)),result,trivial⟩

theorem time (a : Input) : budget a+1 =
    31+a.n*(16*a.n^2+36*width a*a.n+9*a.n+90*(2*width a+1)^2+24) := by
  unfold budget stageCost price
  ring

theorem bound (a : Input) : budget a+1 ≤ 400*(size a+1)^3 := by
  unfold budget stageCost price size
  ring_nf
  omega

theorem room (a : Input) (hw : Cslib.WordRAM.logWidth 9 (size a) ≤ w) :
    top a.n (width a) < 2^w := by
  have le : top a.n (width a) < 8*(size a+1)^3 := by
    unfold top floorPtr scratch column size
    ring_nf
    omega
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (size a)
  apply le.trans_le
  apply le_trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left h 3))
  rw [← pow_mul,show 8 = 2^3 from rfl,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold Cslib.WordRAM.logWidth at hw
  omega

theorem work : UniformComputableInOLogWord encoding (tableEnc ℚ) answer size
    (fun u => (u+1)^3) := by
  apply realizes.work (by decide) pc (by decide : 0 < 400)
  · intro a w hw _
    exact ⟨rfl,State.outputsSlice_initList _ _ rfl,room a hw⟩
  · exact bound

theorem execute (a : Input) (hw : 9 ≤ w) (fit : top a.n (width a) < 2^w) :
    ∃ t, ExecutesSlice w (program.program 8) (.initList (.inl 0) (encoding.encode a))
      ((tableEnc ℚ).encode (answer a)) t ∧ t ≤ budget a+1 :=
  realizes.executesSlice (a := a) (s := (State.initList (M := Q) (.inl 0) (encoding.encode a)).data)
    ⟨rfl,State.outputsSlice_initList _ _ rfl,fit⟩
    (pc.trans_le (Nat.pow_le_pow_right (by decide) hw))

end SC.GramRAM
