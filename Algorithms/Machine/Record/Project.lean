module
public import Algorithms.Machine.Record.Transform
public import Algorithms.Machine.Record.Build

/-! Read one column of fixed-width records. Skipped cells need no
validity proof and the output can precede or follow the input. -/
@[expose] public section
namespace RAMLib.Algebraic.Record
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w p q n j : ℕ} {s : Data (model K less) r} {α : Type*} {xs : List α}

structure Projection (r : ℕ) where
  src : Fin r
  stop : Fin r
  dst : Fin r
  one : Fin r
  stride : Fin r
  offset : Fin r
  tmp : Fin r
  distinct : [src,stop,dst,one,stride,offset,tmp].Nodup

namespace Projection

def body (u : Projection r) : Code (model K less) r :=
  .seq (loadAt u.tmp u.tmp u.src u.offset)
    (.seq (.op (.alu .wordAdd u.src ![u.src,u.stride])) (emit u.dst u.one [u.tmp]))

def project (u : Projection r) : Code (model K less) r :=
  .loop (belowLength u.src u.stop) u.body

def Fixed (u : Projection r) (s t : Data (model K less) r) :=
  ∀ i, i ∉ [u.src,u.dst,u.tmp] → t.regs i = s.regs i

theorem project_spec (u : Projection r) (row : α → List (ℕ ⊕ K)) (value : α → ℕ ⊕ K)
    (width : ∀ x, (row x).length = n) (lt : j < n)
    (atCol : ∀ x, (row x)[j]'(by rwa [width]) = value x)
    (valid : ∀ x ∈ xs, admissible w (value x) = true)
    (cur : s.regs u.src = .inl p) (last : s.regs u.stop = .inl (p+xs.length*n))
    (dest : s.regs u.dst = .inl q) (unit : s.regs u.one = .inl 1)
    (size : s.regs u.stride = .inl n) (idx : s.regs u.offset = .inl j)
    (fit : p+xs.length*n < 2^w) (room : q+xs.length < 2^w)
    (sep : p+xs.length*n ≤ q ∨ q+xs.length ≤ p) (data : OutputsSlice s.mem p (xs.flatMap row)) :
    ∃ t, ExecWithin w u.project s t (xs.length*7+2) ∧ u.Fixed s t ∧
      t.regs u.dst = .inl (q+xs.length) ∧ OutputsSlice t.mem q (xs.map value) ∧
      ∀ i, i < q ∨ q+xs.length ≤ i → t.mem i = s.mem i := by
  have nd := u.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,not_false_eq_true,
    and_true] at nd
  have eq : xs.flatMap (fun x => [value x]) = xs.map value := by rw [List.map_eq_flatMap]
  obtain ⟨t,go,fixed,_,_,out,arr,mem⟩ := transformCost_spec (body := u.body)
    (src := u.src) (last := u.stop) (dst := u.dst) (fun _ => 5) row (fun x => [value x])
    (fun x => by rw [width]; omega) (u.Fixed s) (by
      intro x hx i k d fixed src fin dst _ stop hi _ cells
      rw [width] at stop ⊢
      have stride := (fixed u.stride (by simp only [List.mem_cons,List.not_mem_nil]; grind)).trans size
      have offset := (fixed u.offset (by simp only [List.mem_cons,List.not_mem_nil]; grind)).trans idx
      have one := (fixed u.one (by simp only [List.mem_cons,List.not_mem_nil]; grind)).trans unit
      have read := cells j (by rwa [width])
      rw [atCol] at read
      have load := exec_loadAt (tmp := u.tmp) (dst := u.tmp) src offset
        (by omega : i+j < 2^w) (by rw [read]; exact valid x hx)
      let z := (d.set u.tmp (.inl (i+j))).set u.tmp (d.mem (i+j))
      have next := exec_wordAdd (x := z) (a := u.src) (b := u.stride) (dst := u.src)
        (u := i) (v := n) (by simp [z,Data.set,nd,src]) (by simp [z,Data.set,nd,stride])
        (stop.trans_lt fit)
      let y := z.set u.src (.inl (i+n))
      have keep (a) (ha : a ≠ u.src) (hb : a ≠ u.tmp) : y.regs a = d.regs a := by
        simp [y,z,Data.set,ha,hb]
      obtain ⟨e,put,ptr,chunk,regs,rest⟩ := emit_spec (s := y) (ptr := u.dst) (one := u.one)
        (vs := [value x]) [u.tmp] ((keep _ (by grind) (by grind)).trans dst)
        ((keep _ (by grind) (by grind)).trans one) (by grind) (by simp [nd]) hi
        (by simp [y,z,Data.set,show u.tmp ≠ u.src by grind,read])
        (by simpa [Valid] using valid x hx)
      refine ⟨e,(load.seq (next.seq put)).within,?_,?_,?_,ptr,chunk.slice,rest⟩
      · intro l hl
        have prev := fixed l hl
        simp at hl
        exact (regs l hl.2.1).trans ((keep _ hl.1 hl.2.2).trans prev)
      · exact (regs u.src (by grind)).trans (by simp [y,Data.set])
      exact (regs u.stop (by grind)).trans ((keep _ (by grind) (by grind)).trans fin))
    fit (by rwa [eq,List.length_map]) (by rw [cells_length _ width])
    (by rwa [eq,List.length_map]) (fun _ _ => rfl) cur last dest data
  rw [sum_fixed] at go
  rw [eq,List.length_map] at out mem
  rw [eq] at arr
  exact ⟨t,go,fixed,out,arr,mem⟩

end Projection
end RAMLib.Algebraic.Record
