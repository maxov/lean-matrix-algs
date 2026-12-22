import Algorithms.Laplacian.Sampling.Clique.BatchRun
import Algorithms.Laplacian.Sampling.Quantile.Bucket.Run

/-! Emit a clique directly from the table sampler, reusing the storage
occupied by the now-dead bucket table for output edge weights. -/
namespace GraphAlgorithms.Elim.Clique.Bucket
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
open Quantile.Machine (Preserved)
noncomputable section
variable {n p w N M : ℕ} {a : Star n} {s t : D}

structure Source (N M w : ℕ) (a : Star n) (p : ℕ) (s : D) : Prop extends
    Quantile.Machine.Bucket.Source N M w a.input p s where
  labels : ∃ y, s.regs 16 = .inl y ∧ y+a.input.n ≤ p ∧ Indices s y a.ends

def cost (a : Star n) := 40+165*a.input.n+7*Quantile.scanCost a.input.w a.input.pairs

def full : Block := .seq Quantile.Machine.Bucket.program (.seq prepare emit)

theorem finish_spec {d : D} (h : Bounds s a.input.n) (star : StarData a p s)
    (fit : p+4*a.input.n+3 < 2^w) (wide : n ≤ 2^w)
    (pairs : Quantile.Machine.Pairs p a.input.pairs d)
    (base : d.regs 6 = .inl p) (col : d.regs 4 = .inl (second p a.input.n))
    (kd : ∀ i, Preserved i → d.regs i = s.regs i) (md : Outside s d p (4*a.input.n+3)) :
    ∃ t, ExecWithin w (.seq prepare emit) d t (5+(24*a.input.n+3)) ∧ Result a p s t := by
  let m := a.input.n
  let r := first p m
  let c := second p m
  let v := third p m
  have er : r = p+m+1 := rfl
  have ec : c = r+m+1 := rfl
  have ev : v = c+m+1 := rfl
  change p+4*m+3 < 2^w at fit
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
  have saved : Outside s y p (4*m+3) :=
    fun i hi => (old i (by omega)).trans (md _ (by omega))
  have ready : Header a r c v y := ⟨⟨one,len⟩,rfl,col,rfl,
    star.keep (ky 15 (by decide)) (ky 16 (by decide)) saved le_rfl (by omega)⟩
  obtain ⟨t,loop,data,kt,mt⟩ := emit_spec ready (by omega) (by omega)
    (by omega : v+a.input.n < 2^w) wide
    (fun j => (old _ (by omega)).trans (pairs.fst j))
    (fun j => (old _ (by omega)).trans (pairs.snd j))
  refine ⟨_,prep.within.seq loop.within,⟨?_,kt 5 (by decide),kt 6 (by decide),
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

theorem measured (h : Source N M w a p s) (fit : p+4*a.input.n+3 < 2^w) (wide : n ≤ 2^w) :
    ∃ t, ExecWithin w full s t (cost a) ∧ Result a p s t := by
  obtain ⟨d,run,pairs,base,col,kd,md⟩ := Quantile.Machine.Bucket.measured h.toSource fit
  obtain ⟨t,finish,out⟩ := finish_spec (a := a) ⟨h.one,h.len⟩ ⟨h.weights,h.labels⟩
    fit wide pairs base col kd md
  have eq : cost a =
      Quantile.Machine.Bucket.cost a.input+(5+(24*a.input.n+3)) := by
    unfold cost Quantile.Machine.Bucket.cost
    ring
  rw [eq]
  exact ⟨t,run.seq finish,out⟩

end
end GraphAlgorithms.Elim.Clique.Bucket
