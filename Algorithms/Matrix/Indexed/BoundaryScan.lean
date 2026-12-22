import Algorithms.Machine.Record.FixedFold
import Algorithms.Matrix.Indexed.Boundary

/-! One level costs a single scan of weighted triples. Missing owners use key n and contribute only to the scratch cell. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Boundary
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {m n p q r w : ℕ} {s t : D} {owner : Fin m → Option (Fin n)} {d : Option (Fin n) → ℝ}

variable {es : List (Edge m)}

def cells (es : List (Edge m)) := es.flatMap Edge.cells

theorem cells_length (es : List (Edge m)) : (cells es).length = es.length*3 :=
  Record.cells_length Edge.cells (n := 3) (fun _ => rfl) es

def update (es : List (Edge m)) (d : Option (Fin n) → ℝ) (owner : Fin m → Option (Fin n)) :=
  es.foldl (fun u e => e.add owner u) d

theorem update_eq (es : List (Edge m)) (d : Option (Fin n) → ℝ)
    (owner : Fin m → Option (Fin n)) (i : Fin n) :
    update es d owner (some i) = d (some i) +
      (es.map (fun e => COO.Layered.charge (owner e.src) (owner e.dst) e.weight i)).sum := by
  induction es generalizing d with
  | nil => simp [update]
  | cons e es ih =>
    rw [List.map_cons,List.sum_cons,← add_assoc]
    exact ih (e.add owner d)

def scan : Block := Record.collect 7 1 12 [8,9,10] step

theorem valid (size : m < 2^w) (e : Edge m) : Record.Valid w e.cells := by
  simp [Record.Valid,Edge.cells,admissible,e.src.isLt.trans size,e.dst.isLt.trans size]

theorem scan_spec (room : q+m < 2^w) (lo : p+n < r)
    (fit : r+(cells es).length < 2^w) (a : s.regs 5 = .inl p) (b : s.regs 6 = .inl q)
    (cur : s.regs 7 = .inl r) (inc : s.regs 1 = .inl 1) (stop : s.regs 12 = .inl (r+(cells es).length))
    (src : OutputsSlice s.mem r (cells es)) (k : Keys s q owner) (sep : p+n < q)
    (x : Totals s p d) :
    ∃ t, Exec w scan s t (es.length*22+2) ∧ Totals t p (update es d owner) ∧
      Frame (M := real) (insert 7 work) (Set.Icc p (p+n)) s t := by
  let I (a : Option (Fin n) → ℝ) (u : D) := Totals u p a ∧ Keys u q owner ∧
    u.regs 5 = .inl p ∧ u.regs 6 = .inl q
  obtain ⟨t,run,⟨v,_⟩,_,fr⟩ := Record.fixed_spec (xs := es) (enc := Edge.cells)
    (is := [8,9,10]) (R := work) (W := Set.Icc p (p+n)) (body := step)
    (b := 14) (fun d e => e.add owner d) I (fun _ => rfl) (by decide)
    (valid (by omega : m < 2^w)) (by decide)
    (by intro i hi; simp [work] at hi ⊢; tauto) (by decide)
    (fun _ h => h.2.trans_lt lo)
    (by
      rintro u t z ⟨x,k,base,keys⟩ e
      exact ⟨Column.keep x (fun _ => congrFun e.mem_eq _),Column.keep k (fun _ => congrFun e.mem_eq _),
        (e.reg 5 (by decide)).trans base,(e.reg 6 (by decide)).trans keys⟩)
    (by
      rintro e u t ⟨x,k,base,keys⟩ _ vals
      obtain ⟨z,run,out,fr⟩ := step_spec e room (by omega : p+n < 2^w) base keys vals k x
      exact ⟨z,run,⟨out,Column.frame k fr (by intro i; simp; omega),
        (fr.reg 5 (by decide)).trans base,(fr.reg 6 (by decide)).trans keys⟩,fr⟩)
    ⟨x,k,a,b⟩ cur inc stop fit rfl src
  exact ⟨t,run,v,fr⟩

end MatrixAlgorithms.Indexed.Boundary
