import Algorithms.Matrix.Core.Copy
import Algorithms.Laplacian.Sampling.Quantile.Run

/-! Uniform sampling from three raw vectors of weights and real tickets. -/
namespace GraphAlgorithms.Quantile.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

def enc : ValueEncoding real Input :=
  (encProd vectorEnc (encProd vectorEnc vectorEnc)).comap
    (fun a => (List.ofFn a.w,List.ofFn a.u,List.ofFn a.v)) (by
      rintro ⟨n,w,u,v,_,_,_⟩ ⟨n',w',u',v',_,_,_⟩ e
      simp only [Prod.mk.injEq] at e
      have sz : n = n' := by simpa using congrArg List.length e.1
      subst n'
      obtain rfl := List.ofFn_injective e.1
      obtain rfl := List.ofFn_injective e.2.1
      obtain rfl := List.ofFn_injective e.2.2
      rfl)

abbrev resultEnc : ValueEncoding real (List ℕ × List ℕ) := encProd indexEnc indexEnc

def answer (a : Input) := (indices (a.pick false),indices (a.pick true))

def start : Block :=
  .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.load 2 0)) <|
  .seq (.op (.copy 15 1)) <|
  .seq (.op (.alu .wordAdd 5 ![2,1])) <|
  .seq (.op (.alu .wordAdd 5 ![5,1])) <|
  .seq (.op (.alu .wordAdd 17 ![5,2])) <|
  .seq (.op (.alu .wordAdd 17 ![17,1])) (.op (.alu .wordAdd 4 ![17,2]))

def beginAt (n : ℕ) := n+1+1+n+1+n

theorem start_spec {w : ℕ} {s : D} {a : Input} (zero : s.regs 0 = .inl 0)
    (cells : OutputsSlice s.mem 0 (enc.encode a)) (fit : beginAt a.n < 2^w) :
    ∃ d, Exec w start s d 8 ∧ Source a (beginAt a.n) d ∧ d.mem = s.mem := by
  change OutputsSlice s.mem 0 (vectorEnc.encode (List.ofFn a.w) ++
    (vectorEnc.encode (List.ofFn a.u) ++ vectorEnc.encode (List.ofFn a.v))) at cells
  obtain ⟨weights,rest⟩ := MatrixAlgorithms.split cells
  rw [vector_length,Nat.zero_add] at rest
  obtain ⟨left,right⟩ := MatrixAlgorithms.split rest
  rw [vector_length] at right
  obtain ⟨len,W⟩ := vector_slice.mp weights
  have U := (vector_slice.mp left).2
  have V := (vector_slice.mp right).2
  rw [show a.n+1+(a.n+1)+1 = a.n+1+1+a.n+1 by omega] at V
  unfold beginAt at *
  refine ⟨_,thenDo 7 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 6 (exec_read (a := 0) (by exact zero) len (Nat.two_pow_pos w)
      (decide_eq_true (by omega : a.n < 2^w))) <|
    thenDo 5 (exec_copy (n := 1) rfl (by omega)) <|
    thenDo 4 (exec_wordAdd (u := a.n) (v := 1) rfl rfl (by omega)) <|
    thenDo 3 (exec_wordAdd (u := a.n+1) (v := 1) rfl rfl (by omega)) <|
    thenDo 2 (exec_wordAdd (u := a.n+1+1) (v := a.n) rfl rfl (by omega)) <|
    thenDo 1 (exec_wordAdd (u := a.n+1+1+a.n) (v := 1) rfl rfl (by omega))
      (exec_wordAdd (u := a.n+1+1+a.n+1) (v := a.n) rfl rfl fit),
    ⟨⟨rfl,rfl⟩,rfl,⟨1,rfl,by omega,W⟩,⟨_,rfl,?_,U⟩,⟨_,rfl,le_rfl,V⟩⟩,rfl⟩
  omega

def main : Block := .seq start (.seq program (.op (.alu .wordAdd 6 ![6,2])))

def ready : Rep real 24 Input := fun w a s =>
  entry enc w a s ∧ beginAt a.n+3*a.n+2 < 2^w

theorem realizes : Realizes main ready (slice 6 resultEnc) answer (fun a => 8+(cost a.n+1))
    (fun s t => ∀ n, s.mem 0 = .inl n → Outside s t (beginAt n) (3*n+2)) := by
  rintro w a s ⟨⟨_,_,rfl⟩,fit⟩
  let s := initial (enc.encode a)
  let p := beginAt a.n
  obtain ⟨d,init,h,mem⟩ := start_spec (s := s) (a := a) rfl (initial_slice _)
    (by omega : beginAt a.n < 2^w)
  obtain ⟨t,run,output,base,_,keep,rest⟩ := measured h fit
  have dest := exec_wordAdd (dst := 6) base ((keep 2 (by decide)).trans h.len)
    (by omega : p+a.n < 2^w)
  have left := (index_slice (s := t) (p := p+a.n) (f := a.pick false)).mpr
    ⟨output.left,output.fst⟩
  have right : OutputsSlice t.mem (p+a.n+(indexEnc.encode (indices (a.pick false))).length)
      (indexEnc.encode (indices (a.pick true))) := by
    rw [index_length,show p+a.n+(a.n+1) = p+a.n+1+a.n by omega]
    exact index_slice.mpr ⟨output.right,output.snd⟩
  refine ⟨_,init.within.seq (run.seq dest.within),⟨p+a.n,rfl,by omega,?_,joinSlices left right,?_⟩,?_⟩
  · change p+a.n+(indexEnc.encode (indices (a.pick false)) ++
      indexEnc.encode (indices (a.pick true))).length ≤ _
    rw [List.length_append,index_length,index_length]
    omega
  · have valid (b) : ∀ x ∈ indexEnc.encode (indices (a.pick b)), admissible w x = true := by
      rw [index_cells]
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact decide_eq_true (by omega : a.n < 2^w)
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact decide_eq_true ((a.pick b i).isLt.trans (by omega))
    intro x hx
    exact (List.mem_append.mp hx).elim (valid false x) (valid true x)
  · intro n hn
    have head : s.mem 0 = .inl a.n :=
      (vector_slice.mp (MatrixAlgorithms.split (s := s)
        (l := vectorEnc.encode (List.ofFn a.w))
        (r := vectorEnc.encode (List.ofFn a.u) ++ vectorEnc.encode (List.ofFn a.v))
        (p := 0) (initial_slice _)).1).1
    have eq : a.n = n := Sum.inl.inj (head.symm.trans hn)
    subst n
    exact fun i hi => (rest _ hi).trans (congrFun mem _)

theorem work : UniformComputableInOLogWord enc resultEnc answer Input.n
    (fun n => 1+n*(1+Nat.clog 2 n)) := by
  apply realizes.work (k := 8) (c := 35) (by decide) (by decide) (by decide)
  · intro a w hw fit
    refine ⟨entry_init enc Input.n a w hw fit,?_⟩
    have := (space_of_width hw).2
    unfold beginAt
    omega
  intro a
  unfold cost
  nlinarith

end
end GraphAlgorithms.Quantile.Machine
