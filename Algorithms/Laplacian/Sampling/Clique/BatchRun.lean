import Algorithms.Laplacian.Sampling.Clique.Run
import Algorithms.Laplacian.Elimination.Theory.SampledPivot

namespace GraphAlgorithms.Elim.Clique
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
open Quantile.Machine (Preserved)
noncomputable section
variable {n p w : ℕ} {a : Star n} {s t : D}

abbrev first (p m : ℕ) := p+m+1
abbrev second (p m : ℕ) := first p m+m+1
abbrev third (p m : ℕ) := second p m+m+1

structure Source (a : Star n) (p : ℕ) (s : D) : Prop extends Quantile.Machine.Source a.input p s where
  zero : s.regs 0 = .inl 0
  labels : ∃ y, s.regs 16 = .inl y ∧ y+a.input.n ≤ p ∧ Indices s y a.ends

structure Result (a : Star n) (p : ℕ) (s t : D) : Prop where
  keep : ∀ i, Preserved i → t.regs i = s.regs i
  ret : t.regs 5 = .inl (p+a.input.n)
  left : t.regs 6 = .inl (first p a.input.n)
  right : t.regs 4 = .inl (second p a.input.n)
  values : t.regs 7 = .inl (third p a.input.n)
  h₁ : t.mem (p+a.input.n) = .inl a.input.n
  h₂ : t.mem (first p a.input.n+a.input.n) = .inl a.input.n
  h₃ : t.mem (second p a.input.n+a.input.n) = .inl a.input.n
  data : COO.Arrays t (first p a.input.n) (second p a.input.n) (third p a.input.n) a.result.coords
  rest : Outside s t p (4*a.input.n+3)

def prepare : Block :=
  .seq (.op (.alu .wordAdd 5 ![6,2])) <|
  .seq (.op (.alu .wordAdd 6 ![5,1])) <|
  .seq (storeAt 2 7 4 2) (.op (.alu .wordAdd 7 ![7,1]))

def full : Block := .seq Quantile.Machine.program (.seq prepare emit)

theorem full_spec (h : Source a p s) (fit : p+4*a.input.n+3 < 2^w) (wide : n ≤ 2^w) :
    ∃ t, ExecWithin w full s t (27+a.input.n*(59+20*Nat.clog 2 a.input.n)) ∧ Result a p s t := by
  let m := a.input.n
  let r := first p m
  let c := second p m
  let v := third p m
  have er : r = p+m+1 := rfl
  have ec : c = r+m+1 := rfl
  have ev : v = c+m+1 := rfl
  change p+4*m+3 < 2^w at fit
  obtain ⟨d,run,pairs,base,col,kd,md⟩ := Quantile.Machine.measured h.toSource
    (by omega : p+3*a.input.n+2 < 2^w)
  have one := (kd 1 (by decide)).trans h.one
  have len := (kd 2 (by decide)).trans h.len
  let u := ((d.set 5 (.inl (p+m))).set 6 (.inl r)).set 7 (.inl (c+m))
  let y := (u.write (c+m) (.inl m)).set 7 (.inl v)
  have prep : Exec w prepare d y 5 :=
    thenDo 4 (exec_wordAdd base len (by omega)) <|
    thenDo 3 (exec_wordAdd (u := p+m) (v := 1) rfl (by exact one) (by omega)) <|
    thenDo 1 (exec_storeWordAt (a := c) (i := m) (j := m) (by exact col) (by exact len)
      (by omega) (by decide) (by exact len) (by omega))
      (exec_wordAdd (u := c+m) (v := 1) rfl (by exact one) (by omega))
  have old (i : ℕ) (hi : i ≠ c+m) : y.mem i = d.mem i := Function.update_of_ne hi _ _
  have ky (i : Reg) (hi : Preserved i) : y.regs i = s.regs i := by
    have fact : ∀ i : Reg, Preserved i → i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 7 := by decide
    obtain ⟨n5,n6,n7⟩ := fact i hi
    simp [y,u,Data.set,Data.write,n5,n6,n7,kd i hi]
  have star : StarData a p s := ⟨h.weights,h.labels⟩
  have saved : Outside s y p (4*m+3) :=
    fun i hi => (old i (by omega)).trans (md _ (by omega))
  have ready : Header a r c v y := ⟨⟨one,len⟩,rfl,col,rfl,
    star.keep (ky 15 (by decide)) (ky 16 (by decide)) saved le_rfl (by omega)⟩
  obtain ⟨t,loop,data,kt,mt⟩ := emit_spec ready (by omega) (by omega)
    (by omega : v+a.input.n < 2^w) wide
    (fun j => (old _ (by omega)).trans (pairs.fst j))
    (fun j => (old _ (by omega)).trans (pairs.snd j))
  have eq : 27+a.input.n*(59+20*Nat.clog 2 a.input.n) =
      Quantile.Machine.cost a.input.n+(5+(24*a.input.n+3)) := by
    unfold Quantile.Machine.cost
    ring
  rw [eq]
  refine ⟨_,run.seq (prep.within.seq loop.within),⟨?_,kt 5 (by decide),kt 6 (by decide),
    (kt 4 (by decide)).trans col,kt 7 (by decide),?_,?_,?_,data,?_⟩⟩
  · intro i hi
    exact (kt i ((show ∀ i, Preserved i → Live i by decide) i hi)).trans (ky i hi)
  · exact (mt (p+m) (by omega) (by omega) (by omega)).trans
      ((old _ (by omega)).trans pairs.left)
  · exact (mt (r+m) (by omega) (by omega) (by omega)).trans
      ((old _ (by omega)).trans pairs.right)
  · exact (mt (c+m) (by omega) (by omega) (by omega)).trans (Function.update_self ..)
  intro i hi
  exact (mt i (by omega) (by omega) (by omega)).trans (saved i hi)

/-- Isolates need only the three empty array headers. -/
def isolate : Block :=
  .seq (.op (.copy 5 4)) <|
  .seq (Dense.putWord 2) <| .seq (Dense.putWord 2) <| .seq (Dense.putWord 2) <|
  .seq (.op (.alu .wordAdd 6 ![5,1])) <|
  .seq (.op (.copy 7 4)) (.op (.alu .wordAdd 4 ![6,1]))

theorem isolate_spec (h : Source a p s) (fit : p+4*a.input.n+3 < 2^w) (empty : a.input.n = 0) :
    ∃ t, Exec w isolate s t 10 ∧ Result a p s t := by
  rcases a with ⟨⟨m,x,u,z,hx,hu,hz⟩,ends⟩
  change m = 0 at empty
  subst m
  change p+4*0+3 < 2^w at fit
  have len : s.regs 2 = .inl 0 := h.len
  have one := h.one
  have zero := Nat.two_pow_pos w
  refine ⟨_,thenDo 9 (exec_copy h.dst (by omega)) <|
    thenDo 7 (Dense.put_spec (p := p) (v := 0) (by exact h.dst) (by exact one)
      (by exact len) zero (by omega)) <|
    thenDo 5 (Dense.put_spec (p := p+1) (v := 0) rfl (by exact one)
      (by exact len) zero (by omega)) <|
    thenDo 3 (Dense.put_spec (p := p+1+1) (v := 0) rfl (by exact one)
      (by exact len) zero (by omega)) <|
    thenDo 2 (exec_wordAdd (u := p) (v := 1) rfl (by exact one) (by omega)) <|
    thenDo 1 (exec_copy (n := p+1+1+1) rfl (by omega))
      (exec_wordAdd (u := p+1) (v := 1) rfl (by exact one) (by omega)),
    ⟨?_,rfl,rfl,rfl,rfl,?_,?_,?_,⟨fun j => Fin.elim0 j,fun j => Fin.elim0 j,
      fun j => Fin.elim0 j⟩,?_⟩⟩
  · intro i hi
    have fact : ∀ i : Reg, Preserved i → i ≠ 4 ∧ i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 7 := by decide
    obtain ⟨n4,n5,n6,n7⟩ := fact i hi
    simp [Data.write,Data.set,n4,n5,n6,n7]
  · simp [Data.set,Data.write,Function.update_of_ne (show p ≠ p+1+1 by omega)]
  · simp [first,Data.set,Data.write]
  · simp [second,first,Data.set,Data.write]
  intro i hi
  change i < p ∨ p+(4*0+3) ≤ i at hi
  simp [Data.set,Data.write,show i ≠ p by omega,show i ≠ p+1 by omega,show i ≠ p+1+1 by omega]

def program : Block := .branch (belowLength 0 2) full isolate

theorem measured (h : Source a p s) (fit : p+4*a.input.n+3 < 2^w) (wide : n ≤ 2^w) :
    ∃ t, ExecWithin w program s t (batchCost a.input.n) ∧ Result a p s t := by
  have cmp := wordLt_eval (Nat.two_pow_pos w) (by omega : a.input.n < 2^w) h.zero h.len
  by_cases pos : 0 < a.input.n
  · obtain ⟨t,⟨b,le,exec⟩,out⟩ := full_spec h fit wide
    exact ⟨_,⟨b+1,by unfold batchCost; nlinarith,.branch_pos (cmp.trans (by simp [pos])) exec⟩,out⟩
  obtain ⟨t,exec,out⟩ := isolate_spec h fit (Nat.eq_zero_of_not_pos pos)
  exact ⟨_,⟨10+2,by unfold batchCost; omega,.branch_neg (cmp.trans (by simp [pos])) exec⟩,out⟩

end
end GraphAlgorithms.Elim.Clique
