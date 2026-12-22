import Algorithms.Matrix.Indexed.BoundaryScan

/-! Reuse the edge stream with one row of owner indices per level. A trailing cell ensures progress even for an empty vertex set. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Boundary
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {m n p q r w : ℕ} {s t : D} {owner : Fin m → Option (Fin n)} {d : Option (Fin n) → ℝ}

variable {es : List (Edge m)} {z : ℕ}

def labels (owner : Fin m → Option (Fin n)) : Cells :=
  List.ofFn (fun j => Sum.inl (key (owner j))) ++ [.inl 0]

@[simp] theorem labels_length (owner : Fin m → Option (Fin n)) :
    (labels owner).length = m+1 := by simp [labels]

theorem keys_of_labels (src : OutputsSlice s.mem q (labels owner)) : Keys s q owner := by
  obtain ⟨a,_⟩ := splitCells (show OutputsSlice s.mem q
    (List.ofFn (fun j => Sum.inl (key (owner j))) ++ [.inl 0]) from src)
  intro j
  simpa [Function.comp] using a j.val (by simp)

def start (n : ℕ) := 5+n+1

def first (n : ℕ) (es : List (Edge m)) := start n + (cells es).length

structure Context (w p r z q : ℕ) (es : List (Edge m)) (d : Option (Fin n) → ℝ) (s : D) : Prop where
  one : s.regs 1 = .inl 1
  base : s.regs 5 = .inl p
  cur : s.regs 6 = .inl q
  stop : s.regs 12 = .inl (r+(cells es).length)
  ptr : s.regs 14 = .inl r
  limit : s.regs 15 = .inl z
  stride : s.regs 16 = .inl (m+1)
  sep : p+n < r
  out : Totals s p d
  data : OutputsSlice s.mem r (cells es)
  lo : p+n < q
  edgeFit : r+(cells es).length < 2^w
  fit : z < 2^w

def advance : Block :=
  .seq (.op (.copy 7 14)) (.seq scan (.op (.alu .wordAdd 6 ![6,16])))

theorem advance_spec (h : Context w p r z q es d s) (src : OutputsSlice s.mem q (labels owner))
    (room : q+(labels owner).length ≤ z) :
    ∃ t, Exec w advance s t (1+(es.length*22+2+1)) ∧
      Context w p r z (q+(labels owner).length) es (update es d owner) t ∧
      t.regs 18 = s.regs 18 ∧ ∀ j, j < p ∨ p+n < j → t.mem j = s.mem j := by
  rw [labels_length] at room ⊢
  have lo := h.lo
  have := h.edgeFit
  have := h.fit
  have sep := h.sep
  have k := keys_of_labels (s := s) (owner := owner) src
  have copy := exec_copy (dst := 7) (n := r) h.ptr (by omega : r < 2^w)
  let v := s.set 7 (.inl r)
  obtain ⟨u,run,out,fr⟩ := scan_spec (s := v) (by omega : q+m < 2^w) sep
    (by omega : r+(cells es).length < 2^w) h.base h.cur rfl h.one h.stop h.data k (by omega) h.out
  have inc := exec_wordAdd (x := u) (dst := 6) ((fr.reg 6 (by decide)).trans h.cur)
    ((fr.reg 16 (by decide)).trans h.stride) (by omega : q+(m+1) < 2^w)
  refine ⟨_,copy.seq (run.seq inc),⟨(fr.reg 1 (by decide)).trans h.one,
    (fr.reg 5 (by decide)).trans h.base,rfl,(fr.reg 12 (by decide)).trans h.stop,
    (fr.reg 14 (by decide)).trans h.ptr,(fr.reg 15 (by decide)).trans h.limit,
    (fr.reg 16 (by decide)).trans h.stride,sep,out,?_,by omega,h.edgeFit,h.fit⟩,fr.reg 18 (by decide),?_⟩
  · exact Record.keepSlice h.data (fun j hj _ => fr.mem j (by simp; omega))
  exact fun j hj => fr.mem j (by simp; omega)

def batch : Block := .loop (belowLength 6 15) advance

theorem batch_spec {ls : List (Fin m → Option (Fin n))}
    (h : Context w p r z q es d s) (src : OutputsSlice s.mem q (ls.flatMap labels))
    (endAt : q+(ls.flatMap labels).length = z) :
    ∃ t, Exec w batch s t (ls.length*(es.length*22+6)+2) ∧
      Totals t p (ls.foldl (update es) d) ∧ t.regs 18 = s.regs 18 ∧
      ∀ j, j < p ∨ p+n < j → t.mem j = s.mem j := by
  let I (i : ℕ) (x : Option (Fin n) → ℝ) (u : D) :=
    Context w p r z i es x u ∧ u.regs 18 = s.regs 18 ∧
      ∀ j, j < p ∨ p+n < j → u.mem j = s.mem j
  obtain ⟨t,pass,k,ret,mem⟩ := Record.fold_spec (ptr := 6) (stop := 15) (body := advance)
    (update es) (fun _ => 1+(es.length*22+2+1)) I (by simp)
    (fun _ _ _ a => ⟨a.1.cur,a.1.limit⟩) (by
      rintro l i x u ⟨a,b,c⟩ data room
      obtain ⟨v,run,k,e,f⟩ := advance_spec a data room
      have := a.sep
      have := a.lo
      exact ⟨v,run,⟨k,e.trans b,fun j hj => (f j hj).trans (c j hj)⟩,fun j hj _ => f j (by omega)⟩)
    h.fit endAt ⟨h,rfl,fun _ _ => rfl⟩ src
  rw [Record.sum_fixed,show 1+(es.length*22+2+1)+2 = es.length*22+6 by omega] at pass
  exact ⟨t,pass,k.out,ret,mem⟩

end MatrixAlgorithms.Indexed.Boundary
