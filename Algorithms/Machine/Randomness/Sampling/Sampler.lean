module

public import Algorithms.Machine.Randomness.Sampling.Trials
public import Algorithms.Machine.Algebraic.Function

/-! Capped rejection on the exact-real RAM. The input contains n, k and
a length-prefixed Boolean list. The output is written after the entire list. -/

@[expose] public section

namespace RAMLib.Sampler
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

structure Input where
  n : ℕ
  k : ℕ
  tape : List Bool
  enough : k * width n ≤ tape.length

def enc : ValueEncoding real Input :=
  (encProd encWord (encProd encWord (encList encBool))).comap
    (fun x => (x.n,x.k,x.tape)) (by rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ e; simp_all)

def answer (x : Input) := (result x.n x.k x.tape).map Fin.val

def output : ValueEncoding real (Option ℕ) := encOption encWord

def start : Block :=
  .seq (.op (.load 2 0)) <| .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.load 3 1)) <| .seq (.op (.const 10 (.word 2))) <|
  .seq (.op (.load 10 10)) <| .seq (.op (.const 4 (.word 3))) <|
  .seq (.op (.alu .wordAdd 10 ![4,10])) (.op (.const 9 (.word 0)))

def save : Block := .seq (.op (.store 10 9)) (storeAt 6 11 10 1)
def program : Block := .seq start <| .seq (clog2 2 1 5 6) (.seq trials save)

def ready : Rep real 12 Input := fun w x s =>
  s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 (enc.encode x) ∧
    x.k < 2^w ∧ 2^width x.n < 2^w ∧ 3+x.tape.length+1 < 2^w

variable {s : D} {w p n : ℕ} {x : Input}

theorem start_spec (h : ready w x s) :
    ∃ d, Exec w start s d 8 ∧ d.regs 0 = .inl 0 ∧ d.regs 1 = .inl 1 ∧
      d.regs 2 = .inl x.n ∧ d.regs 3 = .inl x.k ∧ d.regs 4 = .inl 3 ∧
      d.regs 9 = .inl 0 ∧ d.regs 10 = .inl (3+x.tape.length) ∧ d.mem = s.mem ∧
      TapeAt d 3 x.tape := by
  obtain ⟨zero,mem,fk,fp,space⟩ := h
  have fn := (Nat.le_pow_clog Nat.one_lt_two x.n).trans_lt fp
  have encB : (encBool (K := ℝ) (less := fun a b => some (decide (a < b)))).encode =
      (fun b => [.inl b.toNat]) := funext encBool_encode
  simp only [enc,ValueEncoding.encode_comap,encProd_encode,encWord_encode,encList_encode,
    List.cons_append,List.nil_append,outputsSlice_cons,encB,← List.map_eq_flatMap] at mem
  obtain ⟨hn,hk,hlen,data⟩ := mem
  refine ⟨_,thenDo 7 (exec_read zero hn (Nat.two_pow_pos _) (decide_eq_true fn)) <|
    thenDo 6 (exec_word (by omega)) <|
    thenDo 5 (exec_read (a := 1) rfl hk (by omega) (decide_eq_true fk)) <|
    thenDo 4 (exec_word (by omega)) <|
    thenDo 3 (exec_read (a := 2) rfl hlen (by omega) (decide_eq_true (by omega))) <|
    thenDo 2 (exec_word (by omega)) <|
    thenDo 1 (exec_wordAdd (u := 3) (v := x.tape.length) rfl rfl (by omega)) <|
    exec_word (Nat.two_pow_pos _),zero,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro i hi
  have c := data i (by simp [hi])
  rw [List.getElem_map] at c
  exact c

theorem save_spec {o : Option (Fin n)} (one : s.regs 1 = .inl 1) (ptr : s.regs 10 = .inl p)
    (space : p+1 < 2^w) (out : returned s w o) :
    ∃ t, Exec w save s t 3 ∧ slice 10 output w (o.map Fin.val) t ∧
      Frame (M := real) Set.univ {p,p+1} s t := by
  obtain ⟨tag,v,fv,hv,val⟩ := out
  have first := Exec.store (k := w) (x := s) (addr := 10) (src := 9) (a := p)
    (by simp [address,ptr,show p < 2^w by omega]) (by
      rw [tag]; exact decide_eq_true (show o.isSome.toNat < 2^w by cases o; exact Nat.two_pow_pos w; exact (show 1 < 2^w by omega)))
  have second := exec_storeWordAt (s := s.write p (s.regs 9)) (base := 10) (index := 1)
    (src := 6) (tmp := 11) (a := p) (i := 1) ptr one space (by decide) hv fv
  refine ⟨_,first.seq second,⟨p,ptr,by omega,?_,?_,?_⟩,?_⟩
  · cases o <;> simp [output] <;> omega
  · have empty (m : ℕ → ℕ ⊕ ℝ) (a : ℕ) : OutputsSlice m a [] := by simp [OutputsSlice]
    cases o with
    | none => simp [output,Data.write,Data.set,tag,empty]
    | some i => simp [output,Data.write,Data.set,tag,val i rfl,empty]
  · cases o with
    | none => simp [output,admissible]
    | some i =>
      rw [val i rfl] at fv
      simp [output,admissible,fv,show 1 < 2^w by omega]
  · refine ⟨fun i hi => (hi (Set.mem_univ _)).elim,?_⟩
    intro j hj
    simp at hj
    simp [Data.write,Data.set,hj.1,hj.2]

def price (n k : ℕ) (l : List Bool) := 4*width n + used n k l * (7*width n+9)+17

/-- Exact work on every supplied tape, even on exhaustion. The cursor points
to the first unused bit. Only the two output cells can change. -/
theorem exact (h : ready w x s) :
    ∃ t, Exec w program s t (price x.n x.k x.tape) ∧ slice 10 output w (answer x) t ∧
      t.regs 4 = .inl (3+used x.n x.k x.tape * width x.n) ∧
      Frame (M := real) Set.univ {3+x.tape.length,3+x.tape.length+1} s t := by
  obtain ⟨d,st,z,one,hn,hk,cur,flag,ptr,mem,tape⟩ := start_spec h
  obtain ⟨_,_,fk,fp,space⟩ := h
  obtain ⟨e,size,len,pow,f⟩ := clog2_spec 5 6 hn one fp (by decide) (by decide) (by decide)
  have same : TapeAt e 3 x.tape := fun i hi => (congrFun f.mem_eq _).trans (tape i hi)
  obtain ⟨u,run,pos,out,g⟩ := trials_spec ((f.reg 0 (by decide)).trans z)
    ((f.reg 1 (by decide)).trans one) ((f.reg 2 (by decide)).trans hn)
    ((f.reg 3 (by decide)).trans hk) ((f.reg 4 (by decide)).trans cur) len
    ⟨_,fp,pow⟩ ((f.reg 9 (by decide)).trans flag) same x.enough fk fp (by omega)
  obtain ⟨t,finish,ok,last⟩ := save_spec ((g.reg 1 (by decide)).trans ((f.reg 1 (by decide)).trans one))
    ((g.reg 10 (by decide)).trans ((f.reg 10 (by decide)).trans ptr)) space out
  have cost : price x.n x.k x.tape =
      8+(4*width x.n+4+(used x.n x.k x.tape * (7*width x.n+9)+2+3)) := by
    unfold price; omega
  rw [cost]
  refine ⟨t,st.seq (size.seq (run.seq finish)),ok,?_,?_⟩
  · exact (Frame.reg_of_untouched finish.within 4 (by
      simp [save,storeAt,Frame.destination])).trans pos
  · exact ⟨fun i hi => (hi (Set.mem_univ _)).elim,fun j hj => (last.mem j hj).trans
      (congrFun (g.mem_eq.trans (f.mem_eq.trans mem)) j)⟩

end
end RAMLib.Sampler
