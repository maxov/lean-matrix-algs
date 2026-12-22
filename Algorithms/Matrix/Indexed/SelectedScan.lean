import Algorithms.Machine.Record.Fold
import Algorithms.Matrix.Indexed.TestCursor
import Algorithms.Machine.RAM.FoldList

/-! Run the selected-row test for a list of global tables, reusing the
same local accumulator and the same direct-address scratch cells. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Mark
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Sequence
variable {n m w p q r a c z f : ℕ} {s : D}
    {rows : Fin m → Fin n} {labels : Fin n → Fin n} {cap : Vec n}
    {weights flags : Vec m} {K : ℝ}
variable {xs : List (Batch n)} {x : Batch n} {t : D}

structure Selection (rows : Fin m → Fin n) (q z f p a : ℕ) (weights : Vec m)
    (K : ℝ) (s : D) : Prop extends Bounds s m where
  sel : s.regs 19 = .inl q
  dst : s.regs 15 = .inl (p+m)
  table : s.regs 12 = .inl a
  wt : s.regs 22 = .inl z
  ret : s.regs 18 = .inl f
  scale : s.regs 16 = .inr K
  unit : s.regs 17 = .inr 1
  keys : Indices s q rows
  mass : Holds s z weights

def advanceSelected : Block := .seq testSelected slide
def scanSelected : Block := .loop (belowLength 0 23) advanceSelected

def Stable (s t : D) (f p hi m : ℕ) :=
  ∀ j, j < f+1 ∨ f+1+m ≤ j → j < p ∨ hi ≤ j → t.mem j = s.mem j

theorem advanceSelected_spec (sel : Selection rows q z f p a weights K s)
    (cur : Cursor w (a+n) (x::xs) s) (prev : Holds s (f+1) flags)
    (small : m ≤ n) (space : p+m+m ≤ a) (room : a+n < 2^w)
    (low : q+m ≤ f+1) (lo : z+m ≤ f+1) (hi : f+1+m ≤ p) :
    ∃ t, ExecWithin w advanceSelected s t (60*m+36) ∧ Selection rows q z f p a weights K t ∧
      Cursor w (a+n) xs t ∧ Holds t (f+1) (Level.apply weights K flags (x.restrict rows)) ∧
      Stable s t f p (a+n) m := by
  obtain ⟨r,c,keys,vals,l,h,kfit,vfit,ids,caps⟩ := cur.data
  rw [List.length_cons,Nat.succ_mul] at kfit vfit
  rw [List.flatMap_cons] at ids caps
  obtain ⟨first,tail⟩ := splitCells ids
  obtain ⟨value,more⟩ := splitCells caps
  have klen (y : Batch n) : y.ids.length = n := List.length_ofFn
  have vlen (y : Batch n) : y.caps.length = n := List.length_ofFn
  rw [klen] at tail
  rw [vlen] at more
  obtain ⟨u,run,out,fr⟩ := testSelected_spec sel.toBounds sel.sel keys vals sel.dst sel.table
    sel.wt sel.ret sel.scale sel.unit small space room (by omega) (.inr l) (.inr h)
    (by omega) (by omega) (by omega) hi sel.keys ((Levels.words_at).mp first)
    (holds_fields value) sel.mass prev
  have k := Frame.saved run
  obtain ⟨v,step,nk,nv,left,mem⟩ := slide_spec ((k 0 (by decide)).trans cur.zero)
    ((k 1 (by decide)).trans sel.one) ((fr 0 (by omega) (by omega)).trans cur.stride)
    ((k 23 (by decide)).trans cur.left) ((k 20 (by decide)).trans keys)
    ((k 21 (by decide)).trans vals) cur.fit (by omega) (by omega)
  have go : ExecWithin w advanceSelected s v (60*m+36) :=
    (run.seq step.within).mono (by omega)
  have saved := Frame.saved go
  have same : Stable s v f p (a+n) m := fun j hj ij => (congrFun mem j).trans (fr j hj ij)
  refine ⟨v,go,⟨⟨(saved 1 (by decide)).trans sel.one,(saved 2 (by decide)).trans sel.len⟩,
    (saved 19 (by decide)).trans sel.sel,(saved 15 (by decide)).trans sel.dst,
    (saved 12 (by decide)).trans sel.table,(saved 22 (by decide)).trans sel.wt,
    (saved 18 (by decide)).trans sel.ret,(saved 16 (by decide)).trans sel.scale,
    (saved 17 (by decide)).trans sel.unit,
    fun j => (same _ (by omega) (by omega)).trans (sel.keys j),
    fun j => (same _ (by omega) (by omega)).trans (sel.mass j)⟩,
    ⟨(saved 0 (by decide)).trans cur.zero,(same _ (by omega) (by omega)).trans cur.stride,
      left,by have := cur.fit; simp only [List.length_cons] at this; omega,
      r+n,c+n,nk,nv,by omega,by omega,by omega,by omega,
      Record.keepSlice tail (fun j hj _ => same j (by omega) (by omega)),
      Record.keepSlice more (fun j hj _ => same j (by omega) (by omega))⟩,
    fun i => (congrFun mem _).trans (out i),same⟩

theorem scanSelected_spec (sel : Selection rows q z f p a weights K s)
    (cur : Cursor w (a+n) xs s) (prev : Holds s (f+1) flags)
    (small : m ≤ n) (space : p+m+m ≤ a) (room : a+n < 2^w)
    (low : q+m ≤ f+1) (lo : z+m ≤ f+1) (hi : f+1+m ≤ p) :
    ∃ t, ExecWithin w scanSelected s t (xs.length*(60*m+38)+2) ∧
      Holds t (f+1) ((xs.map (Batch.restrict rows)).foldl (Level.apply weights K) flags) ∧
      Stable s t f p (a+n) m := by
  let I (ys : List (Batch n)) (acc : Vec m) (d : D) :=
    Selection rows q z f p a weights K d ∧ Cursor w (a+n) ys d ∧
      Holds d (f+1) acc ∧ Stable s d f p (a+n) m
  obtain ⟨t,go,_,_,out,safe⟩ := RAMLib.foldList (c := belowLength 0 23) (body := advanceSelected)
    (b := 60*m+36) (w := w) (xs := xs) (a := flags) (s := s)
    (fun acc x => Level.apply weights K acc (x.restrict rows)) I (by
      intro ys acc d h
      have g := h.2.1
      rw [wordLt_eval (Nat.two_pow_pos w) g.fit g.zero g.left]
      cases ys <;> simp) (by
      rintro x ys acc d ⟨h,c,bits,fr⟩
      obtain ⟨u,go,next,cursor,out,rest⟩ :=
        advanceSelected_spec h c bits small space room low lo hi
      exact ⟨u,go,next,cursor,out,fun j hj hj' => (rest j hj hj').trans (fr j hj hj')⟩)
    ⟨sel,cur,prev,fun _ _ _ => rfl⟩
  rw [List.foldl_map]
  exact ⟨t,go,out,safe⟩

end MatrixAlgorithms.Indexed.Mark
