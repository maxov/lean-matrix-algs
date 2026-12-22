import Algorithms.Matrix.Order.Quantile

/-! Lower weighted median from two disjoint arrays or two length-prefixed vectors. Keep both vectors available for the next pass. -/
namespace MatrixAlgorithms.Tournament
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n p q z w : ℕ} {s t : D} {xs : List (Fin n)} {x d : Vec n} {a : ℝ}

def halfTarget : Block :=
  .seq (.op (.copy 17 4)) <| .seq (.op (.copy 7 5)) <|
  .seq (.op (.alu .wordAdd 4 ![7,2])) <| .seq (.op (.const 18 (.rational 1))) <|
  .seq (.op (.alu .add 18 ![18,18])) (.op (.alu .div 18 ![11,18]))

def medianAt : Block := .seq Kernel.sum (.seq halfTarget weighted)

def weightedMedian : Block := .seq Vector.pairSetup medianAt

def weightedMedianTime (n : ℕ) := 5 + (1+(1+(n*6+2)) + (6+weightedTime n))

theorem halfTargetAt_spec (h : Bounds s n) (zero : s.regs 0 = .inl 0)
    (base : s.regs 4 = .inl z) (right : s.regs 5 = .inl q) (total : s.regs 11 = .inr a)
    (sep : z+n ≤ q) (wide : 2 < 2^w) (room : q+n+4*n+1 < 2^w) :
    ∃ t, Exec w halfTarget s t 6 ∧ Input w n q (q+n) t ∧
      t.regs 17 = .inl z ∧ t.regs 18 = .inr (a/2) ∧ t.mem = s.mem := by
  refine ⟨_,thenDo 5 (exec_copy base (by omega)) <|
    thenDo 4 (exec_copy (n := q) (by exact right) (by omega)) <|
    thenDo 3 (exec_wordAdd (u := q) (v := n) rfl (by exact h.len) (by omega)) <|
    thenDo 2 exec_one <| thenDo 1 (exec_add (x := 1) (y := 1) rfl rfl)
      (exec_div (x := a) (y := 1+1) (by exact total) rfl (by norm_num)),
    ⟨⟨h.one,h.len⟩,zero,rfl,rfl,le_rfl,by omega,by omega⟩,rfl,?_,rfl⟩
  norm_num [Data.set]

theorem halfTarget_spec (h : Bounds s n) (zero : s.regs 0 = .inl 0)
    (base : s.regs 4 = .inl 1) (right : s.regs 5 = .inl (n+2)) (total : s.regs 11 = .inr a)
    (room : 6*n+3 < 2^w) :
    ∃ t, Exec w halfTarget s t 6 ∧ Input w n (n+2) (n+2+n) t ∧
      t.regs 17 = .inl 1 ∧ t.regs 18 = .inr (a/2) ∧ t.mem = s.mem :=
  halfTargetAt_spec h zero base right total (by omega) (by omega) (by omega)

structure Vectors (x d : Vec n) (s : D) (z : ℕ := 1) (q : ℕ := n+2) : Prop extends Bounds s n where
  zero : s.regs 0 = .inl 0
  keys : s.regs 7 = .inl q
  weights : s.regs 17 = .inl z
  data : Holds s q x
  mass : Holds s z d

def lower (x d : Vec n) := (Order.quantile x d Finset.univ ((∑ i, d i)/2)).1

theorem medianAt_spec (h : Bounds s n) (zero : s.regs 0 = .inl 0)
    (left : s.regs 4 = .inl z) (right : s.regs 5 = .inl q)
    (values : Holds s z d) (keys : Holds s q x)
    (sep : z+n ≤ q) (wide : 2 < 2^w) (room : q+n+4*n+1 < 2^w)
    (nn : ∀ i, 0 ≤ d i) (pos : 0 < ∑ i, d i) :
    ∃ t, ExecWithin w medianAt s t (1+(1+(n*6+2)) + (6+weightedTime n)) ∧
      t.regs 19 = .inr (lower x d) ∧ Vectors x d t z q ∧ Outside s t (q+n) (4*n+1) := by
  obtain ⟨v,sum,total,k,m⟩ := Kernel.sum_spec h left (by omega : n < 2^w)
    (by omega) values
  obtain ⟨y,half,head,base,amt,mem'⟩ := halfTargetAt_spec (w := w) (n := n)
    ⟨(k 1 (by decide)).trans h.one,(k 2 (by decide)).trans h.len⟩
    ((k 0 (by decide)).trans zero) ((k 4 (by decide)).trans left)
    ((k 5 (by decide)).trans right) total sep wide room
  have same := mem'.trans m
  have data : Holds y q x := fun i => (congrFun same _).trans (keys i)
  have mass : Holds y z d := fun i => (congrFun same _).trans (values i)
  obtain ⟨t,run,answer,regs,frame⟩ := weighted_spec head data mass base (by omega)
    amt nn (half_pos pos) (by linarith)
  refine ⟨t,sum.seq (half.within.seq run),answer,
    ⟨⟨(regs 1 (by decide)).trans head.one,(regs 2 (by decide)).trans head.len⟩,
      (regs 0 (by decide)).trans head.zero,(regs 7 (by decide)).trans head.keys,
      (regs 17 (by decide)).trans base,?_,?_⟩,?_⟩
  · exact fun i => (frame _ (.inl (by omega))).trans (data i)
  · exact fun i => (frame _ (.inl (by omega))).trans (mass i)
  exact fun j hj => (frame j hj).trans (congrFun same j)

theorem weightedMedian_spec (zero : s.regs 0 = .inl 0)
    (input : OutputsSlice s.mem 0 (Vector.pairEnc.encode ⟨n,d,x⟩))
    (wide : 8 ≤ w) (room : 6*n+3 < 2^w)
    (nn : ∀ i, 0 ≤ d i) (pos : 0 < ∑ i, d i) :
    ∃ t, ExecWithin w weightedMedian s t (weightedMedianTime n) ∧
      t.regs 19 = .inr (lower x d) ∧ Vectors x d t ∧ Outside s t (n+2+n) (4*n+1) := by
  obtain ⟨u,init,⟨h,right,keys,_⟩,mem⟩ := Vector.pair_setup zero input wide (by
    change (vectorEnc.encode (List.ofFn d) ++ vectorEnc.encode (List.ofFn x)).length ≤ _
    rw [List.length_append,vector_length,vector_length]; omega)
  obtain ⟨t,go,out,keep,fr⟩ := medianAt_spec (w := w) h.toBounds h.zero h.left right
    h.values keys (by omega) (by omega) (by change n+2+n+4*n+1 < _; omega) nn pos
  exact ⟨t,init.within.seq go,out,keep,fun i hi => (fr i hi).trans (congrFun mem i)⟩

end
end MatrixAlgorithms.Tournament
