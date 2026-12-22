import Algorithms.Machine.Algebraic.Credit
import Algorithms.Machine.Record.Fold
import Algorithms.Matrix.Core.Memory

/-! Move the full balance between two indices and record a weighted increment in a second vector. Source and destination may coincide. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Transfers
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {w p q r : ℕ} {s t : D} {d : V → ℝ} {f : E → ℝ} {c : ℝ}

structure Move (V E : Type) where
  src : V
  dst : V
  key : E
  weight : ℝ

def loc {I : Type} [Fintype I] (x : I) := (Fintype.equivFin I x).val

theorem loc_inj {I : Type} [Fintype I] : Function.Injective (loc (I := I)) :=
  fun _ _ eq => (Fintype.equivFin I).injective (Fin.ext eq)

def Move.cells (a : Move V E) : Cells :=
  [.inl (loc a.src),.inl (loc a.dst),.inl (loc a.key),.inr a.weight]

def Move.apply (a : Move V E) (c : ℝ) (f : E → ℝ) (d : V → ℝ) :=
  let m := Function.update d a.src 0
  (Function.update f a.key (f a.key + c*(a.weight*d a.src)),
    Function.update m a.dst (m a.dst+d a.src))

def step : Block :=
  .seq (Column.take 5 8 13 14 16) <| .seq (Column.credit 5 9 13 14 16) <|
  .seq (.op (.alu .mul 13 ![11,13])) <| .seq (.op (.alu .mul 13 ![15,13]))
    (Column.credit 6 10 13 14 16)

def work : Set Reg := {8,9,10,11,13,14,16}

def At (s : D) (p : ℕ) {I : Type} [Fintype I] (x : I → ℝ) :=
  Column s (fun i => p+loc i) Sum.inr x

theorem step_spec (a : Move V E) (lo : p+Fintype.card V ≤ q)
    (fit : q+Fintype.card E < 2^w) (balances : s.regs 5 = .inl p)
    (output : s.regs 6 = .inl q) (rate : s.regs 15 = .inr c)
    (vals : ([8,9,10,11] : List Reg).map s.regs = a.cells) (x : At s p d) (y : At s q f) :
    ∃ t, Exec w step s t 14 ∧ At t p (a.apply c f d).2 ∧ At t q (a.apply c f d).1 ∧
      Frame (M := real) work (Set.Ico p (q+Fintype.card E)) s t := by
  simp only [List.map_cons,List.map_nil,Move.cells,List.cons.injEq] at vals
  obtain ⟨src,dst,key,weight,_⟩ := vals
  have rows (i : V) : loc i < Fintype.card V := (Fintype.equivFin V i).isLt
  have cols (e : E) : loc e < Fintype.card E := (Fintype.equivFin E e).isLt
  have rs := rows a.src
  have rd := rows a.dst
  have ce := cols a.key
  obtain ⟨u,take,amt,clear,e⟩ := Column.take_spec (amount := 13) (tmp := 14) (addr := 16)
    x loc_inj balances src (by omega : p+loc a.src < 2^w) (by decide)
  obtain ⟨v,add,updated,g⟩ := clear.credit_spec (tmp := 14) (addr := 16) loc_inj
    ((e.reg 5 (by decide)).trans balances) ((e.reg 9 (by decide)).trans dst)
    amt (by omega : p+loc a.dst < 2^w) (by decide)
  have first := exec_mul (dst := 13) (w := w)
    ((g.reg 11 (by decide)).trans ((e.reg 11 (by decide)).trans weight))
    ((g.reg 13 (by decide)).trans amt)
  let l := v.set 13 (.inr (a.weight*d a.src))
  have second := exec_mul (s := l) (dst := 13) (a := 15) (b := 13) (w := w)
    (x := c) (y := a.weight*d a.src)
    ((g.reg 15 (by decide)).trans ((e.reg 15 (by decide)).trans rate)) rfl
  let z := l.set 13 (.inr (c*(a.weight*d a.src)))
  have keep : At z q f := Column.keep y (t := z) (by
    intro i
    exact (g.mem _ (by simp; omega)).trans (e.mem _ (by simp; omega)))
  obtain ⟨t,write,out,h⟩ := Column.credit_spec (s := z) (base := 6) (index := 10)
    (amount := 13) (tmp := 14) (addr := 16) (x := a.key) (q := c*(a.weight*d a.src))
    keep loc_inj ((g.reg 6 (by decide)).trans ((e.reg 6 (by decide)).trans output))
    ((g.reg 10 (by decide)).trans ((e.reg 10 (by decide)).trans key))
    rfl (by omega : q+loc a.key < 2^w) (by decide)
  refine ⟨t,take.seq (add.seq (first.seq (second.seq write))),?_,out,?_,?_⟩
  · intro i
    have := rows i
    exact (h.mem _ (by simp; omega)).trans (updated i)
  · intro j hj
    simp [work] at hj
    rw [h.reg _ (by simp [hj])]
    simp [z,l,Data.set,hj,g.reg j (by simp [hj]),e.reg j (by simp [hj])]
  intro j hj
  simp at hj
  exact (h.mem _ (by simp; omega)).trans
    ((g.mem _ (by simp; omega)).trans (e.mem _ (by simp; omega)))

end MatrixAlgorithms.Indexed.Transfers
