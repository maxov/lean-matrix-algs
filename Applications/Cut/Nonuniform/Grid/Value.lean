import Applications.Cut.Nonuniform.Grid.Term

/-! Charge one share of the corresponding ball to each vertex. -/
namespace SC.Compressed
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
variable {n m w p q : ℕ} {s d : Scores.State} {k : Fin n → ℕ} {X : Fin n → ℚ}

def step : Block := .seq event (.op (.alu .wordAdd 3 ![3,1]))

def evaluate : Block :=
  .seq (.seq (.op (.const 3 (.word 0))) (.op (.const 9 (.rational 0))))
    (.loop (belowLength 3 2) step)

def cost (n : ℕ) := 2+(n*(2+((6+(n*(14+2)+2))+8)+1+2)+2)

theorem evaluate_spec (h : Arrays s w p q m k X) :
    ∃ d, ExecWithin w evaluate s d (cost n) ∧ d.regs 9 = .inr (∑ i, price k m X i) := by
  have room := h.keys.fit
  let total (z : ℕ) := ∑ j ∈ Finset.range z, if hj : j < n then price k m X ⟨j,hj⟩ else 0
  let I (i : ℕ) (a : Scores.State) := Arrays a w p q m k X ∧ a.regs 3 = .inl i ∧
    a.regs 9 = .inr (total i)
  let b := (s.set 3 (.inl 0)).set 9 (.inr 0)
  have start : Exec (M := Q) w (.seq (.op (.const 3 (.word 0))) (.op (.const 9 (.rational 0))))
      s b 2 := thenDo 1 (exec_word (Nat.two_pow_pos _)) exec_zero
  have init : I 0 b :=
    ⟨h.keep (Frame.scratch start.within {3,9} (by decide)) (by decide),rfl,by simp [b,total,Data.set]⟩
  have iter (j : ℕ) (a : Scores.State) (inv : I j a) (lt : j < n) :
      ∃ v, ExecWithin w step a v (2+((6+(n*(14+2)+2))+8)+1) ∧ I (j+1) v := by
    obtain ⟨arr,idx,old⟩ := inv
    obtain ⟨d,run,val⟩ := event_spec ⟨j,lt⟩ arr idx old
    have fr := Frame.scratch run {9,10,11,12,13,14,15,16,17} (by decide)
    have bump := exec_wordAdd (dst := 3) ((fr.reg 3 (by decide)).trans idx)
      ((fr.reg 1 (by decide)).trans arr.one) (show j+1 < 2^w by omega)
    refine ⟨_,run.seq bump.within,(arr.keep fr (by decide)).keep (Frame.set ..) (by decide),rfl,?_⟩
    rw [show total (j+1) = total j+price k m X ⟨j,lt⟩ by simp [total,Finset.sum_range_succ,lt]]
    exact val
  obtain ⟨v,run,_,_,val⟩ := scan 3 2 (show n < 2^w by omega) I
    (fun _ _ a => ⟨a.2.1,a.1.len⟩) init iter
  have eq : total n = ∑ i, price k m X i := by simp [total,← Fin.sum_univ_eq_sum_range]
  rw [eq] at val
  exact ⟨v,start.within.seq run,val⟩

structure Input where
  m : ℕ
  n : ℕ
  k : Fin n → ℕ
  X : Fin n → ℚ

def answer (a : Input) := ∑ i, price a.k a.m a.X i

def encoding : ValueEncoding Q Input :=
  (encProd Rational.scalar (encProd Rational.vector Rational.vector)).comap
    (fun a => ((a.m : ℚ), List.ofFn (fun i => (a.k i : ℚ)),List.ofFn a.X)) (by
      rintro ⟨m,n,k,X⟩ ⟨u,v,l,Y⟩ h
      simp only [Prod.mk.injEq,Nat.cast_inj] at h
      obtain ⟨rfl,hk,hX⟩ := h
      have e : n = v := by simpa using congrArg List.length hX
      subst v
      have eq : k = l := by
        funext i
        exact Nat.cast_injective (R := ℚ) (congrFun (List.ofFn_injective hk) i)
      rw [eq,List.ofFn_injective hX])

def header : Block :=
  .seq (.op (.load 6 0)) <| .seq (.op (.const 1 (.word 1))) <| .seq (.op (.load 2 1)) <|
  .seq (.op (.const 4 (.word 2))) <| .seq (.op (.alu .wordAdd 5 ![4,2])) <|
  .seq (.op (.alu .wordAdd 5 ![5,1])) <| .seq (.op (.const 7 (.rational 1))) (.op (.alu .add 8 ![7,7]))

theorem header_spec (a : Input) (base : s.regs 0 = .inl 0)
    (cells : OutputsSlice s.mem 0 (encoding.encode a)) (fit : 2+a.n+1+a.n < 2^w) :
    ∃ d, Exec w header s d 8 ∧ Arrays d w 2 (2+a.n+1) a.m a.k a.X ∧ d.regs 0 = .inl 0 := by
  change OutputsSlice s.mem 0 (.inr (a.m : ℚ) ::
    (Rational.vector.encode (List.ofFn (fun i => (a.k i : ℚ))) ++
      Rational.vector.encode (List.ofFn a.X))) at cells
  rw [outputsSlice_cons] at cells
  obtain ⟨c,v⟩ := splitCells cells.2
  have len : (Rational.vector.encode (List.ofFn (fun i => (a.k i : ℚ)))).length = a.n+1 := by
    rw [vectorCells,List.length_cons,List.length_ofFn]
  rw [len,show 0+1+(a.n+1) = 2+a.n by omega] at v
  obtain ⟨n,k⟩ := vectorSlice.mp c
  refine ⟨_,thenDo 7 (exec_read base cells.1 (by omega) rfl) <|
    thenDo 6 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 5 (exec_read (a := 1) (v := .inl a.n) rfl n (by omega)
      (decide_eq_true (show a.n < 2^w by omega))) <|
    thenDo 4 (exec_word (by omega : 2 < 2^w)) <|
    thenDo 3 (exec_wordAdd (u := 2) (v := a.n) rfl rfl (by omega)) <|
    thenDo 2 (exec_wordAdd (u := 2+a.n) (v := 1) rfl rfl (by omega)) <|
    thenDo 1 exec_one (exec_add (x := 1) (y := 1) rfl rfl),
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,⟨by omega,k⟩,⟨fit,(vectorSlice.mp v).2⟩⟩,base⟩
  simp [Data.set,one_add_one_eq_two]

end SC.Compressed
