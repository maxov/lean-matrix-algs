import Algorithms.Laplacian.Schur.Machine.Finish
import Algorithms.Graph.LapMatrix.Solve

namespace GraphAlgorithms.Schur.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.SparseFactor
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n w p q r c v : ℕ} {s t : D} {A : Mat n} {k i : Fin n} {l : List (Edit n)}

def initializeFactor : Block :=
  .seq (.op (.copy 19 6)) <| .seq (.op (.copy 6 5)) <|
  .seq (.op (.alu .wordAdd 18 ![19,2])) <| .seq (.op (.alu .wordAdd 7 ![18,14])) <|
  .seq (.op (.alu .wordAdd 12 ![7,1])) <| .seq (.op (.alu .wordAdd 13 ![12,2])) <|
  .seq (.op (.alu .wordAdd 13 ![13,1])) <| .seq (.op (.alu .wordAdd 20 ![13,2])) <|
  .seq (.op (.alu .wordAdd 20 ![20,1])) <|
  .seq (.op (.const 16 (.word 0))) (.op (.const 17 (.word 0)))

theorem initializeFactor_spec (args : Elimination.Input n p (tmp p n) s)
    (data : Holds s p (Dense.flat A)) (room : limit p n < 2^w) :
    ∃ t, Exec w initializeFactor s t 11 ∧ Live p (build A []) t ∧
      t.regs 17 = .inl 0 ∧ t.regs 7 = .inl (finish p n) ∧ t.mem = s.mem := by
  have r : rows p n = finish p n+1 := rfl
  have c : cols p n = rows p n+n*n+1 := rfl
  have v : vals p n = cols p n+n*n+1 := rfl
  have a : tmp p n = p+n*n := rfl
  have b : column p n = tmp p n+n*n := rfl
  have f : finish p n = column p n+n := rfl
  unfold limit at room
  unfold initializeFactor
  refine ⟨_,thenDo 10 (exec_copy args.inv (by omega)) <|
    thenDo 9 (exec_copy (n := p) (by exact args.mat) (by omega)) <|
    thenDo 8 (exec_wordAdd (u := tmp p n) (v := n*n) rfl (by exact args.len) (by omega)) <|
    thenDo 7 (exec_wordAdd (u := column p n) (v := n) rfl (by exact args.dim) (by omega)) <|
    thenDo 6 (exec_wordAdd (u := finish p n) (v := 1) rfl (by exact args.one) (by omega)) <|
    thenDo 5 (exec_wordAdd (u := rows p n) (v := n*n) rfl (by exact args.len) (by omega)) <|
    thenDo 4 (exec_wordAdd (u := rows p n+n*n) (v := 1) rfl (by exact args.one) (by omega)) <|
    thenDo 3 (exec_wordAdd (u := cols p n) (v := n*n) rfl (by exact args.len) (by omega)) <|
    thenDo 2 (exec_wordAdd (u := cols p n+n*n) (v := 1) rfl (by exact args.one) (by omega)) <|
    thenDo 1 (exec_word (Nat.two_pow_pos w)) (exec_word (Nat.two_pow_pos w)),
    ⟨⟨⟨⟨args.one,args.len⟩,rfl,args.dim,rfl,rfl⟩,rfl,rfl,rfl⟩,data,⟨rfl,?_⟩⟩,rfl,rfl,rfl⟩
  constructor <;> intro i <;> exact Fin.elim0 i

def factorize : Block := .seq initializeFactor (.seq stages packFactor)
def factorTime (n z : ℕ) := 11+(time n+packFactorTime n z)

theorem factorize_spec (net : Network A) (args : Elimination.Input n p (tmp p n) s)
    (zero : s.regs 0 = .inl 0) (data : Holds s p (Dense.flat A)) (room : limit p n < 2^w) :
    ∃ t, ExecWithin w factorize s t (factorTime n (raw A).ops.length) ∧
      Prepared (finish p n) (packed net) t ∧ t.regs 15 = s.regs 15 ∧
      (∀ j, j < p ∨ limit p n ≤ j → t.mem j = s.mem j) := by
  obtain ⟨d,init,live,idx,ptr,same⟩ := initializeFactor_spec args data room
  obtain ⟨e,run,done,z,b,frame⟩ := stages_spec net live idx room
  have saved : e.regs 7 = d.regs 7 := by
    apply Frame.reg_of_untouched run
    exact fun o ho => of_decide_eq_true (List.all_eq_true.mp (by decide :
      (stages.ops.all (fun o => decide (Frame.destination o ≠ some 7))) = true) o ho)
  obtain ⟨t,put,ready,rhs,mem⟩ := packFactor_spec net done
    (z.trans ((Elimination.keeps init 0 (by decide)).trans zero)) (saved.trans ptr) room
  exact ⟨_,init.within.seq (run.seq put.within),ready,
    rhs.trans (b.trans (Elimination.keeps init 15 (by decide))),
    fun j hj => (mem j hj).trans ((frame j hj).trans (congrFun same j))⟩

open LapMatrix

abbrev base (n m : ℕ) := start false n m
abbrev storedAt (n m : ℕ) := finish (base n m) n
abbrev endAt (n m : ℕ) := limit (base n m) n

def setup : Block := .seq (prepare false) factorize
def setupTime (n m z : ℕ) := assembleTime false n m+factorTime n z

variable {a : System}

theorem input_length (a : System) : (sysEnc.encode a).length = base a.n a.m := by
  change (enc.encode a.toRequest ++ vectorEnc.encode (List.ofFn a.b)).length = _
  rw [List.length_append,length,vector_length]
  change stop a.n a.m+(a.n+1) = stop a.n a.m+1+a.n
  omega

theorem setup_spec (net : Network a.A) (zero : s.regs 0 = .inl 0)
    (data : OutputsSlice s.mem 0 (sysEnc.encode a)) (room : endAt a.n a.m < 2^w) :
    ∃ t, ExecWithin w setup s t (setupTime a.n a.m (raw a.A).ops.length) ∧
      Prepared (storedAt a.n a.m) (packed net) t ∧ t.regs 15 = .inl (rhs false a.n a.m) ∧
      OutputsSlice t.mem 0 (sysEnc.encode a) ∧
      (∀ j, j < base a.n a.m ∨ endAt a.n a.m ≤ j → t.mem j = s.mem j) := by
  have ptr : destInv false a.n a.m = tmp (base a.n a.m) a.n := rfl
  have bound : destInv false a.n a.m ≤ endAt a.n a.m := by
    rw [ptr]; unfold endAt limit vals cols rows finish column; omega
  obtain ⟨d,init,args,src,mat,mem⟩ := prepare_spec false zero (system_slices data).1
    (bound.trans_lt room)
  obtain ⟨t,run,out,vec,frame⟩ := factorize_spec net args
    ((Elimination.keeps init 0 (by decide)).trans zero) mat room
  refine ⟨_,init.within.seq run,out,vec.trans src,keepSlice data ?_,?_⟩
  · intro i hi
    rw [input_length] at hi
    simpa using (frame i (.inl hi)).trans (mem i (.inl hi))
  · intro j hj
    apply (frame j hj).trans
    change base a.n a.m+a.n*a.n ≤ endAt a.n a.m at bound
    exact mem j (hj.imp_right fun le => bound.trans le)

end
end GraphAlgorithms.Schur.Machine
