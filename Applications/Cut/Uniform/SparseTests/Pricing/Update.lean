import Applications.Cut.Uniform.SparseTests.Pricing.Run
import Applications.Cut.Uniform.SparseTests.RAM.Step
import Algorithms.Matrix.Indexed.Encode
import Algorithms.Matrix.Vector.Readback

/-! Reuse the pricing writer for an update. The median vector and the
quality parameter precede the ordinary weight and coordinate record.
Both the number of tests and the number of coordinates are live counts. -/
noncomputable section
namespace UniformCut.SparseTests.Pricing
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Registers RAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {m q z p r c b w v d : ℕ} {a : Stream (m+q) m z} {x : Vec (m+q)} {s : D} {med : Vec m}

def updateSpace (n m z : ℕ) := last (offset n m) n m z+1+n
def updateBits (n m k : ℕ) := max 8 ((updateSpace (m+k*n) m (m*(1+2*k))).log2+1)

theorem updateSpace_lt {n k : ℕ} (a : q ≤ k*n) (d : z ≤ m*(1+2*k)) :
    updateSpace (m+q) m z < 2^(updateBits n m k) := by
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le
    (Nat.lt_log2_self (n := updateSpace (m+k*n) m (m*(1+2*k))))
    (Nat.pow_le_pow_right (by decide) (le_max_right ..)))
  unfold updateSpace last dest cols rows offset
  omega

def updateRecord (a : Stream (m+q) m z) (x : Vec (m+q)) (med : Vec m) (K : ℚ) :=
  (vectorEnc.encode (List.ofFn med) ++ [Sum.inr (K:ℝ)]) ++ request a x

def writeUpdate (m p r b d : ℕ) (K : ℚ) : Block :=
  .seq (.seq (header m p r (b+m+2)) write)
    (rename (Registers.initial (by decide : 7 ≤ 24))
      (Record.Prefix.build (b+24) (.seq (Encode.column d m) (Record.Prefix.rational K))))

theorem writeUpdate_spec (h : Sources p r c a x s) (tests : s.regs 17 = .inl q)
    (packed : s.regs 18 = .inl c) (safe : Before p r c b (m+q) m z)
    (valid : Record.Valid v (coords a)) (data : Holds s d med) (low : d+m ≤ b)
    (fit : updateSpace (m+q) m z < 2^w) (room : b+24+2^w < 2^v) (K : ℚ) :
    ∃ t, ExecWithin v (writeUpdate m p r b d K) s t (7*(m+q)+14*m+14*z+59) ∧
      OutputsSlice t.mem (b+24) (updateRecord a x med K) ∧
      ∀ j, j < b → t.mem j = s.mem j := by
  have extent : b+m+2+24+(request a x).length ≤ b+24+2^w := by
    rw [request_length]
    unfold updateSpace last dest cols rows offset weightPtr at fit
    omega
  have safe' : Before p r c (b+m+2) (m+q) m z := by
    obtain ⟨l,t,u⟩ := safe
    constructor <;> omega
  obtain ⟨y,head,state,out,_,old⟩ := header_spec h tests packed safe' (by omega : b+m+2+24 < 2^v)
  obtain ⟨e,pass,_,_,tail,rest⟩ := writer (x := x) safe (by omega) room valid
    (b+m+2+24) y (by omega) extent state out
  have vec : Holds e d med := fun i => (rest (d+i.val) (by omega)).trans
    ((old _ (by omega)).trans (data i))
  have prefixLen : (vectorEnc.encode (List.ofFn med) ++ [Sum.inr (α := ℕ) (K:ℝ)]).length = m+2 := by
    rw [List.length_append,vector_length]
    rfl
  have prefixJob := (Encode.vector (lo := b+24) room (by omega) (by omega) vec).seq
    (Record.Prefix.rational_spec room K)
  obtain ⟨f,go,pre,fr⟩ := Record.Prefix.build_spec prefixJob (by omega)
    (by rw [prefixLen]; omega) room
  obtain ⟨t,put,eq,_⟩ := invokeWithin (x := e) (by decide : 7 ≤ 24) go
  subst f
  refine ⟨_,((head.within.seq pass).seq put).mono (by omega),joinSlices pre ?_,?_⟩
  · rw [prefixLen,show b+24+(m+2) = b+m+2+24 by omega]
    exact Record.keepSlice tail (fun j hj _ => fr j (.inr (by rw [prefixLen]; omega)))
  intro j hj
  exact (fr j (by omega)).trans ((rest j (by omega)).trans (old j (by omega)))

def applyUpdate (b : ℕ) : Block :=
  rename (Registers.initial (by decide : 6 ≤ 24)) <|
    Spill.runSlice b (.seq (.op (.const 0 (.word 0))) RAM.step) 21

theorem applyUpdate_spec (K : ℚ) (input : OutputsSlice s.mem (b+24) (updateRecord a x med K))
    (wide : 8 ≤ w) (fit : updateSpace (m+q) m z < 2^w) (room : b+24+2^w < 2^v) :
    ∃ t, ExecWithin v (applyUpdate b) s t (10*(1+(20*(m+q)+10*m+48*z+63))+6) ∧
      slice 3 vectorEnc v (List.ofFn (a.next K x med)) t ∧
      (∀ j, t.regs 3 = .inl j → b+24 ≤ j ∧ j+1+(m+q) ≤ b+24+2^w) ∧ ∀ j, j < b → t.mem j = s.mem j := by
  let y : D := Spill.state 24 b s.mem
  have cells : OutputsSlice y.mem 0 (vectorEnc.encode (List.ofFn med) ++
      .inr (K:ℝ) :: request a x) := by
    rw [updateRecord,List.append_assoc] at input
    intro i hi
    simp only [y,Spill.state,zero_add]
    exact input i hi
  obtain ⟨t,go,out⟩ := step_spec (s := y.set 0 (.inl 0)) (a := a) (K := (K:ℝ))
    (med := med) (x := x) rfl cells wide fit
  let f := Registers.initial (show 6 ≤ 24 by decide)
  obtain ⟨u,run,ans,region,fr⟩ := Spill.runSlice_spec (s := view f s)
    room.le ((exec_word (Nat.two_pow_pos w)).seq go).within out
  obtain ⟨t,call,eq,_⟩ := invokeWithin (x := s) (by decide : 6 ≤ 24) run
  subst u
  obtain ⟨j,key,ok,endAt,data,valid⟩ := ans
  refine ⟨_,call,⟨j,key,ok,endAt,data,valid⟩,?_,fun i hi => fr i (.inl hi)⟩
  intro l hl
  obtain ⟨lo,hi⟩ := region l hl
  rw [vector_length] at hi
  exact ⟨lo,by omega⟩

def update (m p r b d : ℕ) (K : ℚ) : Block :=
  .seq (writeUpdate m p r b d K) (.seq (applyUpdate b)
    (rename (Registers.initial (by decide : 15 ≤ 24)) (Readback.dynamic p)))

def updateTime (n m z : ℕ) :=
  7*n+14*m+14*z+59+(10*(1+(20*n+10*m+48*z+63))+6+(7*n+7))

theorem update_spec (h : Sources p r c a x s) (tests : s.regs 17 = .inl q)
    (packed : s.regs 18 = .inl c) (safe : Before p r c b (m+q) m z)
    (valid : Record.Valid v (coords a)) (data : Holds s d med) (low : d+m ≤ b)
    (wide : 8 ≤ w) (fit : updateSpace (m+q) m z < 2^w) (room : b+24+2^w < 2^v) (K : ℚ) :
    ∃ t, ExecWithin v (update m p r b d K) s t (updateTime (m+q) m z) ∧
      Holds t p (a.next K x med) ∧
      t.regs 8 = s.regs 8 ∧ t.regs 17 = s.regs 17 ∧ t.regs 18 = s.regs 18 ∧
      ∀ j, j < p → t.mem j = s.mem j := by
  obtain ⟨y,init,input,old⟩ := writeUpdate_spec h tests packed safe valid data low fit room K
  obtain ⟨u,pass,⟨j,ptr,_,_,out,_⟩,lim,keep⟩ := applyUpdate_spec (a := a)
    (x := x) (med := med) K input wide fit room
  obtain ⟨lo,hi⟩ := lim j ptr
  obtain ⟨len,vec⟩ := (vector_slice (s := u)).mp out
  have sep := safe.weights
  obtain ⟨e,copy,res,_,_,fr⟩ := Readback.dynamic_spec
    (s := view (Registers.initial (by decide : 15 ≤ 24)) u) (p := p)
    (j := j) (y := a.next K x med) ptr len vec (by omega) (by omega : j+(m+q+2) ≤ 2^v)
  obtain ⟨t,put,eq,_⟩ := invoke (x := u) (by decide : 15 ≤ 24) copy
  subst e
  have run := init.seq (pass.seq put.within)
  refine ⟨t,run,res,Frame.saved run 8 (by rfl),Frame.saved run 17 (by rfl),
    Frame.saved run 18 (by rfl),?_⟩
  exact fun i hi => (fr i (.inl hi)).trans ((keep i (by omega)).trans (old i (by omega)))

end UniformCut.SparseTests.Pricing
