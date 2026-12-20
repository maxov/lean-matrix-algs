import MatrixAlgorithms.OperatorInput
import MatrixAlgorithms.VectorCompose

/-! Use one matrix-vector product twice. The norm is computed before
the addition so that the sum can safely overwrite the intermediate. -/
namespace MatrixAlgorithms.Shared
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel Operator
noncomputable section

abbrev output := encProd encReal vectorEnc

def finish : Block :=
  .seq (point 14 20 22) <| .seq Vector.square <|
  .seq (.op (.store 19 11)) <| .seq (storeAt 14 10 19 1) <|
  .seq (.op (.copy 4 23)) (update (.seq (pair 22) (.op (.alu .add 8 ![8,9]))))

variable {m q u p w : ℕ} {s : D} {v y : Vec m}

/-- Both the separate-buffer case and the alias u = p+2 use this block. -/
theorem finish_spec (head : Header s m) (ptr : s.regs 19 = .inl p)
    (rhs : s.regs 20 = .inl q) (tmp : s.regs 22 = .inl u) (out : s.regs 23 = .inl (p+2))
    (sep : q+m ≤ p) (later : p+2 ≤ u) (room : u+m < 2^w)
    (hv : Holds s u v) (hy : Holds s q y) :
    ∃ t, ExecWithin w finish s t (17*m+14) ∧
      slice 19 output w (dotProduct v v,List.ofFn (v+y)) t ∧ Outside s t p (m+2) := by
  obtain ⟨d,start,bounds,r,l,saved,mem⟩ := point_spec head head.rows rhs tmp
    (by decide) (by decide) (by omega : m < 2^w) (by omega) (by omega)
  obtain ⟨e,sq,acc,keep,eq⟩ := Vector.square_spec (x := v) bounds l
    (by omega : m < 2^w) room.le (fun i => (congrFun mem _).trans (hv i))
  have ret := (keep 19 (by decide)).trans ((saved 19 (by decide)).trans ptr)
  have one := (keep 1 (by decide)).trans bounds.one
  have size := (keep 14 (by decide)).trans ((saved 14 (by decide)).trans head.rows)
  have fit : m < 2^w := by omega
  have store := Exec.store (k := w) (x := e) (addr := 19) (src := 11) (a := p)
    (by simp [real,model,address,ret,show p < 2^w by omega])
    (by simp [real,model,admissible,acc])
  rw [acc] at store
  let f := e.write p (.inr (dotProduct v v))
  have len := exec_storeAt (x := f) (tmp := 10) (src := 14) (base := 19) (index := 1)
    (a := p) (i := 1) ret one (by omega : p+1 < 2^w) (by decide)
    (by change admissible w (e.regs 14) = true; rw [size]; exact decide_eq_true fit)
  change Exec w _ _ ((f.set 10 (.inl (p+1))).write (p+1) (e.regs 14)) 2 at len
  rw [size] at len
  let g := (f.set 10 (.inl (p+1))).write (p+1) (.inl m)
  have move := exec_copy (s := g) (dst := 4) (a := 23) (n := p+2)
    (by exact (keep 23 (by decide)).trans ((saved 23 (by decide)).trans out)) (by omega : p+2 < 2^w)
  let b := g.set 4 (.inl (p+2))
  have same (i : ℕ) (hi : i < p ∨ p+2 ≤ i) : b.mem i = s.mem i := by
    simp [b,g,f,Data.set,Data.write,Function.update_of_ne (by omega : i ≠ p+1),
      Function.update_of_ne (by omega : i ≠ p),eq,mem]
  have plus := binary_one (op := (.op (.alu .add 8 ![8,9]))) (f := (· + ·)) rfl
    (fun _ _ _ _ ha hb => exec_add ha hb)
  obtain ⟨t,sum,_,result,k,rest⟩ := zip_spec (s := b) (x := v) (y := y)
    (lhs := 22) (p := u) (q := q) (out := p+2) plus
    ⟨one,(keep 2 (by decide)).trans bounds.len⟩
    ((keep 22 (by decide)).trans ((saved 22 (by decide)).trans tmp))
    ((keep 5 (by decide)).trans r) rfl (by decide) (by omega : p+2+m ≤ 2^w)
    fit room.le (by omega) (.inr later) (by omega)
    (fun i => (same _ (by omega)).trans (hv i)) (fun i => (same _ (by omega)).trans (hy i))
  have run := start.within.seq (sq.seq (store.seq (len.seq (move.seq sum))).within)
  have first : t.mem p = .inr (dotProduct v v) :=
    (rest p (by omega)).trans (by simp [b,g,f,Data.set,Data.write])
  have second : t.mem (p+1) = .inl m :=
    (rest _ (by omega)).trans (by simp [b,g,Data.set,Data.write])
  refine ⟨t,run.mono (by omega),⟨p,(k 19 (by decide)).trans ret,by omega,?_,?_,?_⟩,
    fun i hi => (rest i (by omega)).trans (same i (by omega))⟩
  · change p + (.inr (dotProduct v v) :: vectorEnc.encode (List.ofFn (v+y))).length ≤ 2^w
    rw [List.length_cons,vector_length]; omega
  · change OutputsSlice t.mem p (.inr (dotProduct v v) :: vectorEnc.encode (List.ofFn (v+y)))
    rw [outputsSlice_cons,vector_slice]
    exact ⟨first,second,result⟩
  · intro z hz
    change z ∈ (.inr (dotProduct v v) :: vectorEnc.encode (List.ofFn (v+y))) at hz
    rw [vector_cells] at hz
    simp only [List.mem_cons,List.mem_ofFn] at hz
    rcases hz with rfl|rfl|⟨i,rfl⟩
    · rfl
    · exact decide_eq_true fit
    · rfl

variable {F : Shape} (op : Family F)

def result (z : Request F) :=
  let v := op.action z.a z.x
  (dotProduct v v,List.ofFn (v+z.y))

def prepare (reuse : Bool) : Block :=
  .seq locate <| .seq (.op (.alu .wordAdd 23 ![19,1])) <|
    .seq (.op (.alu .wordAdd 23 ![23,1])) (.op (.alu .wordAdd 22 ![23,if reuse then 0 else 14]))

def call (code : Block) := invoke code 16 18 1 22
def program (code : Block) (reuse : Bool) : Block := .seq (prepare reuse) (.seq (call code) finish)

def extra (reuse : Bool) (m : ℕ) := if reuse then 0 else m

theorem prepare_spec {z : Request F} {reuse : Bool}
    (zero : s.regs 0 = .inl 0) (h : z.Stored op s)
    (room : z.limit op+2+extra reuse z.m < 2^w) :
    ∃ d, Exec w (prepare reuse) s d 12 ∧ Located op z d ∧
      d.regs 23 = .inl (z.limit op+2) ∧ d.regs 22 = .inl (z.limit op+2+extra reuse z.m) ∧
      d.mem = s.mem := by
  obtain ⟨e,start,b,mem⟩ := locate_spec op zero h (by omega : z.limit op < 2^w)
  have increment : e.regs (if reuse then 0 else 14) = .inl (extra reuse z.m) := by
    cases reuse
    · exact b.rows
    · exact b.zero
  unfold prepare
  refine ⟨_,thenDo 3 start <| thenDo 2 (exec_wordAdd b.next b.one (by omega)) <|
    thenDo 1 (exec_wordAdd (u := z.limit op+1) (v := 1) rfl (by exact b.one) (by omega))
      (exec_wordAdd (u := z.limit op+2) (v := extra reuse z.m) rfl ?_ room),
    ⟨⟨b.zero,b.one,b.rows⟩,b.cols,b.rhs,b.matrix,b.next⟩,rfl,rfl,mem⟩
  cases reuse <;> exact increment

def time (z : Request F) := op.cost z.a z.x + 17*z.m + 30

theorem product {z : Request F} {reuse : Bool} (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 ((requestEnc op).encode z))
    (room : z.limit op+2+extra reuse z.m+z.m < 2^w) :
    ∃ d e, Exec w (prepare reuse) s d 12 ∧
      ExecWithin w (call op.code) d e (4+op.cost z.a z.x) ∧ Located op z e ∧
      e.regs 23 = .inl (z.limit op+2) ∧ e.regs 22 = .inl (z.limit op+2+extra reuse z.m) ∧
      Holds e (z.limit op+2+extra reuse z.m) (op.action z.a z.x) ∧ Holds e z.right z.y ∧
      Outside s e (z.limit op+2+extra reuse z.m) z.m := by
  have h := z.unpack op stored
  have eq : z.limit op = z.base+(op.cells z.a).length := rfl
  have ep : z.base = z.right+z.m+1 := rfl
  have er : z.right = z.n+1+1 := rfl
  obtain ⟨d,start,b,out,tmp,mem⟩ := prepare_spec op zero h
    (by omega : z.limit op+2+extra reuse z.m < 2^w)
  obtain ⟨e,run,_,v,keep,rest⟩ := Implements.invoke_spec (x := z.x) (op.correct z.a) b.toHeader
    b.cols b.matrix b.one tmp (by decide) (by decide) (by decide)
    ⟨by omega,by omega,room⟩ (by rw [mem]; exact h.data)
    (fun i => (congrFun mem _).trans (h.x i))
  exact ⟨d,e,start,run,⟨b.toHeader.keep keep,(keep 16 (by decide)).trans b.cols,
    (keep 20 (by decide)).trans b.rhs,(keep 18 (by decide)).trans b.matrix,
    (keep 19 (by decide)).trans b.next⟩,(keep 23 (by decide)).trans out,(keep 22 (by decide)).trans tmp,
    v,fun i => (rest _ (by omega)).trans ((congrFun mem _).trans (h.y i)),
    fun i hi => (rest i hi).trans (congrFun mem _)⟩

/-- The intermediate states expose the sole linked operator invocation,
including the four moves. In either placement these are the same three
executions that constitute the time proof. -/
theorem once {z : Request F} {reuse : Bool} (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 ((requestEnc op).encode z))
    (room : z.limit op+2+extra reuse z.m+z.m < 2^w) :
    ∃ d e t, Exec w (prepare reuse) s d 12 ∧
      ExecWithin w (call op.code) d e (4+op.cost z.a z.x) ∧
      ExecWithin w finish e t (17*z.m+14) ∧ slice 19 output w (result op z) t ∧
      Outside s t (z.limit op) (2+extra reuse z.m+z.m) := by
  obtain ⟨d,e,start,run,b,out,tmp,v,y,rest⟩ := product op zero stored room
  obtain ⟨t,last,res,frame⟩ := finish_spec b.toHeader b.next b.rhs tmp out
    (by unfold Request.limit Request.base; omega) (by omega) room v y
  exact ⟨_,_,_,start,run,last,res,fun i hi => (frame i (by omega)).trans (rest i (by omega))⟩

theorem verified (reuse : Bool) :
    Realizes (program op.code reuse)
      (fun w z s => s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 ((requestEnc op).encode z) ∧
        z.limit op+2+extra reuse z.m+z.m < 2^w)
      (slice 19 output) (result op) (time op)
      (fun s t => ∃ z : Request F, OutputsSlice s.mem 0 ((requestEnc op).encode z) ∧
        Outside s t (z.limit op) (2+extra reuse z.m+z.m)) := by
  rintro w z s ⟨zero,stored,room⟩
  obtain ⟨d,e,t,start,run,last,res,rest⟩ := once op zero stored room
  exact ⟨_,(start.within.seq (run.seq last)).mono (by unfold time; omega),res,z,stored,rest⟩

theorem work (reuse : Bool) {c : ℕ} {size : Request F → ℕ}
    (pc : (program op.code reuse).size < 2^8) (pos : 0 < c)
    (bound : ∀ z, time op z + 1 ≤ c*(size z+1)) :
    UniformComputableInO (requestEnc op) output (result op) size (· + 1)
      (fun z w => Cslib.WordRAM.logWidth 8 (z.limit op) ≤ w) := by
  apply (verified op reuse).workAt pc pos _ bound
  intro z w hw _
  have := (space_of_width hw).2
  refine ⟨rfl,initial_slice _,?_⟩
  unfold Request.limit Request.base extra at *
  split <;> omega

theorem dense_work (reuse : Bool) :
    UniformComputableInO (requestEnc rows) output (result rows)
      (fun z => z.m*(z.n+1)) (· + 1)
      (fun z w => Cslib.WordRAM.logWidth 8 (z.limit rows) ≤ w) := by
  apply work rows reuse (c := 38) (by cases reuse <;> decide) (by decide)
  intro z
  change z.m*(9*z.n+11)+7+17*z.m+30+1 ≤ 38*(z.m*(z.n+1)+1)
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 9]
  omega

theorem sparse_work (reuse : Bool) :
    UniformComputableInO (requestEnc triples) output (result triples)
      (fun z => z.m+z.a.1) (· + 1)
      (fun z w => Cslib.WordRAM.logWidth 8 (z.limit triples) ≤ w) := by
  apply work triples reuse (c := 46) (by cases reuse <;> decide) (by decide)
  intro z
  change 4*z.m+16*z.a.1+15+17*z.m+30+1 ≤ 46*(z.m+z.a.1+1)
  omega

end
end MatrixAlgorithms.Shared
