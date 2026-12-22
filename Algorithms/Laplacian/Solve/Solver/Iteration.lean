import Algorithms.Graph.Incidence.Degree
import Algorithms.Matrix.Operator.Call

/-! Three edge arrays, the input vector and a runtime iteration count.
Smoothing and solver refinement share the result buffer, Laplacian
scratch, zero initialization and return convention. -/
namespace GraphAlgorithms.Iteration
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

structure Input where
  n : ℕ
  m : ℕ
  G : Graph n m
  x : Vec n
  k : ℕ

def enc : ValueEncoding real Input :=
  (encProd COO.triplesEnc (encProd vectorEnc encWord)).comap
    (fun z => (z.G.coords.triples,List.ofFn z.x,z.k)) (by
      rintro ⟨n,m,G,x,k⟩ ⟨r,l,H,y,j⟩ h
      obtain ⟨g,hx,rfl⟩ := (show G.coords.triples = H.coords.triples ∧
        List.ofFn x = List.ofFn y ∧ k = j by simpa only [Prod.mk.injEq] using h)
      have hn : n = r := by simpa using congrArg List.length hx
      have hm : m = l := by simpa [COO.triples] using congrArg (fun t => t.2.2.length) g
      subst r l
      have hg : G = H := Graph.cells_inj (congrArg COO.triplesEnc.encode g)
      rw [hg,List.ofFn_injective hx])

instance : RealEncodable Input := ⟨enc⟩

variable (z : Input) {w : ℕ} {s t : D}

def out := COO.width z.m + z.n + 1
def dest := out z + 1
def image := dest z + z.n

theorem layout : enc.encode z = z.G.cells ++ (vectorEnc.encode (List.ofFn z.x) ++ [.inl z.k]) := rfl

theorem offsets : z.G.cells.length+1 = COO.width z.m ∧
    COO.width z.m+z.n+1 = out z ∧ out z+1 = dest z ∧ dest z+z.n = image z := by
  rw [Graph.cells,COO.triples_length]
  exact ⟨rfl,rfl,rfl,rfl⟩

structure Fixed (w : ℕ) (s : D) : Prop extends Header s z.n where
  count : s.regs 16 = .inl z.k
  rhs : s.regs 18 = .inl (COO.width z.m)
  vec : s.regs 19 = .inl (dest z)
  img : s.regs 20 = .inl (image z)
  ret : s.regs 21 = .inl (out z)
  data : OutputsSlice s.mem 0 z.G.cells
  input : Holds s (COO.width z.m) z.x
  room : image z+z.n < 2^w
  fits : z.k < 2^w

theorem Fixed.keep {z : Input} (h : Fixed z w s)
    (k : ∀ i, Live i → i ≠ 15 → i ≠ 17 → t.regs i = s.regs i)
    (mem : ∀ a < dest z, t.mem a = s.mem a) : Fixed z w t := by
  have off := offsets z
  exact ⟨⟨(k 0 (by decide) (by decide) (by decide)).trans h.zero,
    (k 1 (by decide) (by decide) (by decide)).trans h.one,
    (k 14 (by decide) (by decide) (by decide)).trans h.rows⟩,
    (k 16 (by decide) (by decide) (by decide)).trans h.count,
    (k 18 (by decide) (by decide) (by decide)).trans h.rhs,
    (k 19 (by decide) (by decide) (by decide)).trans h.vec,
    (k 20 (by decide) (by decide) (by decide)).trans h.img,
    (k 21 (by decide) (by decide) (by decide)).trans h.ret,
    keepSlice h.data (fun i hi => mem _ (by omega)),
    fun i => (mem _ (by omega)).trans (h.input i),h.room,h.fits⟩

def setup : Block :=
  .seq COO.locate <| .seq (.op (.load 14 14)) <| .seq (.op (.copy 18 12)) <|
  .seq (.op (.alu .wordAdd 16 ![12,14])) <| .seq (.op (.alu .wordAdd 21 ![16,1])) <|
  .seq (.op (.load 16 16)) <| .seq (.op (.alu .wordAdd 19 ![21,1])) <|
  .seq (.op (.alu .wordAdd 20 ![19,14])) <| .seq (.op (.copy 4 20)) <|
  .seq (.op (.copy 13 20)) <| .seq (.op (.copy 12 6)) (.op (.const 17 (.word 0)))

theorem setup_spec (zero : s.regs 0 = .inl 0) (stored : OutputsSlice s.mem 0 (enc.encode z))
    (room : image z+z.n < 2^w) (fits : z.k < 2^w) :
    ∃ e, Exec w setup s e 21 ∧ Fixed z w e ∧ e.regs 17 = .inl 0 ∧
      Edges.Table z.G z.G.weight w 1 (COO.columns z.m) (COO.weights z.m) (COO.weights z.m)
        (image z) e ∧ e.regs 13 = .inl (image z) ∧ e.mem = s.mem := by
  rw [layout] at stored
  obtain ⟨cells,rest⟩ := MatrixAlgorithms.split stored
  obtain ⟨len,mat⟩ := COO.unpack_arrays (A := z.G.coords) cells
  simp only [zero_add] at mat
  rw [zero_add,Graph.cells,COO.triples_length] at rest
  obtain ⟨vec,count⟩ := MatrixAlgorithms.split rest
  rw [vector_length,show COO.height z.m+(z.n+1) = COO.width z.m+z.n by unfold COO.width; omega,
    outputsSlice_cons] at count
  obtain ⟨num,x⟩ := vector_slice.mp vec
  have off := offsets z
  have ep : COO.width z.m = COO.height z.m+1 := rfl
  have wf : COO.width z.m < 2^w := by omega
  have hr : 1+z.m ≤ image z := by unfold COO.width COO.height COO.weights COO.columns at off; omega
  have hc : COO.columns z.m+z.m ≤ image z := by unfold COO.width COO.height COO.weights at off; omega
  have hv : COO.weights z.m+z.m ≤ image z := by unfold COO.width COO.height at off; omega
  obtain ⟨d,loc,h,mem⟩ := COO.locate_spec zero len wf
  have edges := mat.keep (d := d) (len := z.n) (p := image z) (fun i _ => congrFun mem i) hr hc hv
  unfold setup
  refine ⟨_,thenDo 11 loc <|
    thenDo 10 (exec_read (a := COO.height z.m) (v := .inl z.n) h.h
      ((congrFun mem _).trans num) (by omega) (decide_eq_true (show z.n < 2^w by omega))) <|
    thenDo 9 (exec_copy (n := COO.width z.m) (by exact h.w) wf) <|
    thenDo 8 (exec_wordAdd (u := COO.width z.m) (v := z.n) (by exact h.w) rfl (by omega)) <|
    thenDo 7 (exec_wordAdd (u := COO.width z.m+z.n) (v := 1) rfl (by exact h.one) (by omega)) <|
    thenDo 6 (exec_read (a := COO.width z.m+z.n) (v := .inl z.k) rfl
      ((congrFun mem _).trans count.1) (by omega) (decide_eq_true fits)) <|
    thenDo 5 (exec_wordAdd (u := out z) (v := 1) rfl (by exact h.one) (by omega)) <|
    thenDo 4 (exec_wordAdd (u := dest z) (v := z.n) rfl rfl (by omega)) <|
    thenDo 3 (exec_copy (n := image z) rfl (by omega)) <|
    thenDo 2 (exec_copy (n := image z) rfl (by omega)) <|
    thenDo 1 (exec_copy (n := COO.weights z.m) (by exact h.val) (by omega))
      (exec_word (Nat.two_pow_pos w)),
    ⟨⟨h.zero,h.one,rfl⟩,rfl,rfl,rfl,rfl,rfl,fun i hi => (congrFun mem _).trans (cells i hi),
      fun i => (congrFun mem _).trans (x i),room,fits⟩,rfl,
    ⟨⟨⟨h.one,h.len⟩,h.row,h.col,h.val,rfl,rfl⟩,⟨edges.row,edges.col,edges.weight⟩,edges.weight,hr,hc,hv,hv,by omega⟩,rfl,mem⟩

def clear : Block :=
  .seq (.op (.copy 13 19)) <| .seq (.op (.const 8 (.rational 0))) (alloc 13 14 11 1 8)

theorem clear_spec (h : Fixed z w s) :
    ∃ t, ExecWithin w clear s t (4*z.n+5) ∧ Preserves s t ∧
      Holds t (dest z) (0 : Vec z.n) ∧ Outside s t (dest z) z.n := by
  have room := h.room
  have off := offsets z
  have a := exec_copy (dst := 13) h.vec (by omega : dest z < 2^w)
  let d := s.set 13 (.inl (dest z))
  have b := exec_zero (s := d) (dst := 8) (w := w)
  let e := d.set 8 (.inr 0)
  obtain ⟨t,run,_,_,_,filled,frame⟩ := alloc_spec (s := e) (ptr := 13) (len := 14)
    (limit := 11) (one := 1) (value := 8) (v := .inr 0) (base := dest z) (n := z.n)
    rfl h.rows h.one rfl (by omega : dest z+z.n < 2^w) rfl (by decide) (by decide) (by decide)
  have all : ExecWithin w clear s t (4*z.n+5) := (a.within.seq (b.within.seq run.within)).mono (by omega)
  exact ⟨_,all,preserves all (by decide),fun i => filled i i.isLt,
    fun i hi => frame.mem i (by simp; omega)⟩

def finish : Block := .op (.store 21 14)

theorem finish_spec (h : Fixed z w s) {y : Vec z.n} (data : Holds s (dest z) y) :
    ∃ t, Exec w finish s t 1 ∧ slice 21 vectorEnc w (List.ofFn y) t ∧
      t.regs = s.regs ∧ Outside s t (out z) 1 := by
  have off := offsets z
  have room := h.room
  have wr := Exec.store (k := w) (x := s) (addr := 21) (src := 14) (a := out z)
    (by change address w (s.regs 21) = _; simp [address,h.ret,show out z < 2^w by omega])
    (by change admissible w (s.regs 14) = true; rw [h.rows]; exact decide_eq_true (by omega))
  rw [h.rows] at wr
  refine ⟨_,wr,vector_result (s := s.write (out z) (.inl z.n)) (x := y)
    h.ret (by omega) (by simp [Data.write]) ?_,rfl,?_⟩
  · intro j
    exact (Function.update_of_ne (by omega : out z+1+j.val ≠ out z) _ _).trans (data j)
  · intro j hj
    exact Function.update_of_ne (by omega : j ≠ out z) _ _

end
end GraphAlgorithms.Iteration
