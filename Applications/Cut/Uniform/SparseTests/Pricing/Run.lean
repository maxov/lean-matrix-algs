import Applications.Cut.Uniform.SparseTests.Pricing.Input

/-! One pricing invocation from a resident packed table, capacities
and live weights. The scratch allocation is independent of their contents. -/
noncomputable section
namespace UniformCut.SparseTests.Pricing
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {m q z p r c b w v : ℕ} {a : Stream (m+q) m z} {x : Vec (m+q)} {s : D}

def clear (b : ℕ) : Block :=
  .seq (.op (.const 0 (.word 0))) <| .seq (.op (.const 5 (.word b))) (storeAt 0 11 5 0)

def load (m p r b : ℕ) : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.const 4 (.word (b+24)))) <|
  .seq (.op (.const 6 (.word m))) <| .seq (.op (.alu .wordAdd 2 ![6,17])) <|
  .seq (.op (.const 12 (.word r))) <| .seq (.op (.const 13 (.word p))) <|
  .seq (.op (.load 7 18)) <| .seq (.op (.alu .wordAdd 7 ![7,1])) (.op (.alu .wordAdd 7 ![7,7]))

def privateBits (n m k : ℕ) :=
  max 8 ((Pricing.workspace (m+k*n) m (m*(1+2*k))).log2+1)

theorem workspace_lt {n k : ℕ} (a : q ≤ k*n) (d : z ≤ m*(1+2*k)) :
    workspace (m+q) m z < 2^(privateBits n m k) := by
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le
    (Nat.lt_log2_self (n := workspace (m+k*n) m (m*(1+2*k))))
    (Nat.pow_le_pow_right (by decide) (le_max_right ..)))
  unfold workspace last dest cols rows
  omega

def header (m p r b : ℕ) : Block := .seq (clear b) (load m p r b)

theorem header_spec (h : Sources p r c a x s) (tests : s.regs 17 = .inl q)
    (packed : s.regs 18 = .inl c) (safe : Before p r c b (m+q) m z) (room : b+24 < 2^v) :
    ∃ t, Exec v (header m p r b) s t 13 ∧ Loaded p r c a x t ∧ t.regs 4 = .inl (b+24) ∧
      t.mem b = .inl 0 ∧ ∀ j, j ≠ b → t.mem j = s.mem j := by
  have len : s.mem c = .inl z := (index_slice.mp (MatrixAlgorithms.split (s := s)
    (l := indexEnc.encode (indices a.row)) (r := indexEnc.encode (indices a.col)) h.pairs).1).1
  obtain ⟨hp,hr,hc⟩ := safe
  have put : ∃ d, Exec v (clear b) s d 4 ∧
      d.regs 17 = .inl q ∧ d.regs 18 = .inl c ∧ d.mem b = .inl 0 ∧
      ∀ j, j ≠ b → d.mem j = s.mem j := by
    refine ⟨_,thenDo 3 (exec_word (Nat.two_pow_pos v)) <|
      thenDo 2 (exec_word (by omega : b < 2^v))
        (exec_storeWordAt (a := b) (i := 0) (j := 0) rfl rfl (by omega) (by decide)
          rfl (Nat.two_pow_pos v)),tests,packed,by simp [Data.write],?_⟩
    intro j hj
    simp [Data.write,Data.set,hj]
  obtain ⟨d,go,num,ptr,zero,keep⟩ := put
  have source : Sources p r c a x d :=
    h.keep ⟨hp,hr,hc⟩ (fun j hj => keep j (by omega))
  have setup : ∃ t, Exec v (load m p r b) d t 9 ∧ Loaded p r c a x t ∧
      t.regs 4 = .inl (b+24) ∧ t.mem = d.mem := by
    refine ⟨_,thenDo 8 (exec_word (by omega : 1 < 2^v)) <| thenDo 7 (exec_word room) <|
      thenDo 6 (exec_word (by omega : m < 2^v)) <|
      thenDo 5 (exec_wordAdd (u := m) (v := q) rfl (by exact num) (by omega)) <|
      thenDo 4 (exec_word (by omega : r < 2^v)) <| thenDo 3 (exec_word (by omega : p < 2^v)) <|
      thenDo 2 (exec_read (a := c) (by exact ptr) ((keep _ (by omega)).trans len)
        (by omega) (decide_eq_true (by omega : z < 2^v))) <|
      thenDo 1 (exec_wordAdd (u := z) (v := 1) rfl rfl (by omega))
        (exec_wordAdd (u := z+1) (v := z+1) rfl rfl (by omega)),
      ⟨⟨source.weights,source.caps,source.pairs⟩,rfl,rfl,rfl,by rw [coord_length]; rfl,rfl,rfl,ptr⟩,rfl,rfl⟩
  obtain ⟨t,run,loaded,out,mem⟩ := setup
  exact ⟨_,go.seq run,loaded,out,(congrFun mem _).trans zero,
    fun j hj => (congrFun mem _).trans (keep j hj)⟩

def price (m p r b : ℕ) : Block := .seq (.seq (header m p r b) write) (quoteAt b)

def cost (n m z : ℕ) := 7*n+7*m+14*z+45 + time n m z

theorem price_spec (h : Sources p r c a x s) (tests : s.regs 17 = .inl q)
    (packed : s.regs 18 = .inl c) (safe : Before p r c b (m+q) m z)
    (valid : Record.Valid v (coords a)) (wide : 8 ≤ w) (fit : workspace (m+q) m z < 2^w)
    (room : b+24+2^w < 2^v) :
    ∃ t, ExecWithin v (price m p r b) s t (cost (m+q) m z) ∧
      slice 3 vectorEnc v (List.ofFn (a.price (Vector.normalized x))) t ∧
      (∀ j, t.regs 3 = .inl j → b+24 ≤ j ∧ j+1+m ≤ b+24+2^w) ∧
      t.regs 8 = s.regs 8 ∧ t.regs 17 = s.regs 17 ∧ t.regs 18 = s.regs 18 ∧ t.regs 19 = s.regs 19 ∧
      ∀ j, j < b ∨ b+24+2^w ≤ j → t.mem j = s.mem j := by
  have extent : b+24+(request a x).length ≤ b+24+2^w := by
    rw [request_length]
    unfold workspace last dest cols rows at fit
    omega
  obtain ⟨d,head,state,out,zero,old⟩ := header_spec h tests packed safe
    (by omega : b+24 < 2^v)
  obtain ⟨e,pass,_,_,data,rest⟩ := writer (x := x) safe (by omega) room valid
    (b+24) d (by omega) extent state out
  have first := head.within.seq pass
  obtain ⟨t,go,ans,region,keep,fr⟩ := quoteAt_spec (s := e) (a := a) (x := x)
    ((rest b (by omega)).trans zero) data wide fit room.le
  refine ⟨_,(first.seq go).mono (by unfold cost; omega),ans,region,
    (keep 8 (by decide)).trans (Frame.saved first 8 (by rfl)),
    (keep 17 (by decide)).trans (Frame.saved first 17 (by rfl)),
    (keep 18 (by decide)).trans (Frame.saved first 18 (by rfl)),
    (keep 19 (by decide)).trans (Frame.saved first 19 (by rfl)),?_⟩
  intro j hj
  rw [fr _ hj,rest _ (by omega),old _ (by omega)]

end UniformCut.SparseTests.Pricing
