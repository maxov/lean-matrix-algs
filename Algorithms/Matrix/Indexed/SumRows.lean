import Algorithms.Matrix.Indexed.SumBucket
import Algorithms.Matrix.Indexed.Stable
import Algorithms.Machine.Record.VariableFold

/-! Visit a list of vertices, accumulating each incidence with a
different owner. The cost counts the actual lengths of their lists. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Boundary
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Sequence
variable {V I : Type} {m n p w a j : ℕ} {s : D} {e : V ≃ Fin m}
    {owner : V → Option (Fin n)} {q : Buckets V I} {other : I → V} {wt : I → ℝ}

def readRow : Block := .seq (Record.read 3 1 [4]) sumRow

def sumRows : Block := .loop (belowLength 3 7) readRow

theorem Sources.readRow_spec {x : V} {z : ℝ} (live : Sources e owner a p q other wt w s)
    (room : p+m ≤ 2^w) (fit : n < 2^w) (cur : s.regs 3 = .inl j) (sum : s.regs 8 = .inr z)
    (small : j+1 < 2^w) (cell : OutputsSlice s.mem j (Stable.cell e x)) :
    ∃ t, ExecWithin w readRow s t ((q x).length*13+8) ∧ t.regs 3 = .inl (j+1) ∧
      t.regs 8 = .inr (z+rowCharge q other wt owner x) ∧
      Sources e owner a p q other wt w t ∧ t.mem = s.mem := by
  obtain ⟨u,read,next,vals,keep,fr⟩ := Record.read_spec [4] cur live.one
    (by decide) (by decide) (by decide) (by decide) small
    (vs := Stable.cell e x) rfl ⟨(outputsSlice_cons.mp cell).1,trivial⟩
    (by simp [Stable.cell,Record.Valid,admissible]; omega)
  have ready : Sources e owner a p q other wt w u := live.keep
    (keep _ (by decide) (by decide)) (keep _ (by decide) (by decide))
    (keep _ (by decide) (by decide)) (keep _ (by decide) (by decide)) fr
  obtain ⟨v,run,same,value⟩ := ready.sumRow (x := x) room fit
    (List.cons.inj vals).1 ((keep 8 (by decide) (by decide)).trans sum)
  have cost : ExecWithin w readRow s v ((q x).length*13+8) :=
    (read.within.seq run).mono (by simp; omega)
  exact ⟨v,cost,(Frame.saved run 3 (by decide)).trans next,value,ready.keep
    (Frame.saved run 0 (by decide)) (Frame.saved run 1 (by decide))
    (Frame.saved run 5 (by decide)) (Frame.saved run 9 (by decide)) same,same.trans fr⟩

theorem Sources.sumRows (h : Sources e owner a p q other wt w s) (room : p+m ≤ 2^w)
    (fit : n < 2^w) (xs : List V) (src : OutputsSlice s.mem j (Stable.keys e xs))
    (ptr : s.regs 3 = .inl j) (stop : s.regs 7 = .inl (j+xs.length))
    (acc : s.regs 8 = .inr 0) (endAt : j+xs.length < 2^w) :
    ∃ t, ExecWithin w Boundary.sumRows s t
        ((xs.map (fun x => (q x).length*13+10)).sum+2) ∧ t.mem = s.mem ∧
      t.regs 8 = .inr (xs.map (rowCharge q other wt owner)).sum := by
  let P (i : ℕ) (z : ℝ) (d : D) := d.regs 3 = .inl i ∧ d.regs 7 = .inl (j+xs.length) ∧
    d.regs 8 = .inr z ∧ Sources e owner a p q other wt w d ∧ d.mem = s.mem
  have init : P j 0 s := ⟨ptr,stop,acc,h,rfl⟩
  obtain ⟨t,go,_,_,out,_,mem⟩ := Record.foldWithin_spec
    (body := readRow) (ptr := 3) (stop := 7) (enc := Stable.cell e) (xs := xs)
    (fun z x => z+rowCharge q other wt owner x) (fun x => (q x).length*13+8) P
    (fun _ => Nat.zero_lt_succ _) (fun _ _ _ h => ⟨h.1,h.2.1⟩) (by
      rintro x _ i z d ⟨cur,last,sum,live,eq⟩ cell hi
      have one : i+1 ≤ j+xs.length := hi
      obtain ⟨v,cost,next,value,after,mem⟩ :=
        live.readRow_spec room fit cur sum (one.trans_lt endAt) cell
      exact ⟨v,cost,⟨next,(Frame.saved cost 7 (by decide)).trans last,value,after,
        mem.trans eq⟩,fun k _ _ => congrFun mem k⟩)
    endAt (congrArg (j+·) (Stable.keys_length e xs)) init src
  refine ⟨t,go,mem,?_⟩
  rw [List.sum_eq_foldl,List.foldl_map]
  exact out

end MatrixAlgorithms.Indexed.Boundary
