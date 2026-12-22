import Algorithms.Matrix.Indexed.Kernel
import Algorithms.Matrix.Vector.Arithmetic

/-! The encoded inputs are an index list and a vector, preceded for scatter
by the contribution vector. Only the index list or the destination is updated.
Both programs charge by the number of requests, independently of vector size. -/

namespace MatrixAlgorithms
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

abbrev indexEnc : ValueEncoding real (List ℕ) := encList encWord

def indices {m n : ℕ} (f : Fin m → Fin n) := List.ofFn fun i => (f i).val

variable {m n p : ℕ} {s : D}

theorem index_cells (f : Fin m → Fin n) : indexEnc.encode (indices f) =
    .inl m :: List.ofFn (fun i => Sum.inl (β := ℝ) (f i).val) := by
  have h : (encWord (less := fun a b : ℝ => some (decide (a < b)))).encode =
      (fun i => [Sum.inl (β := ℝ) i]) := funext fun i => encWord_encode i
  simp only [indices, indexEnc, encList_encode, List.length_ofFn, h, ← List.map_eq_flatMap,
    List.map_ofFn, Function.comp_def]

@[simp] theorem index_length (f : Fin m → Fin n) :
    (indexEnc.encode (indices f)).length = m+1 := by rw [index_cells]; simp

theorem index_slice {f : Fin m → Fin n} :
    OutputsSlice s.mem p (indexEnc.encode (indices f)) ↔
      s.mem p = .inl m ∧ Indices s (p+1) f := by
  rw [index_cells, outputsSlice_cons]
  apply and_congr_right
  intro _
  constructor
  · intro h i
    simpa using h i.val (by simp)
  · intro h i hi
    simpa using h ⟨i, by simpa using hi⟩

namespace Indexed

structure Lookup where
  m : ℕ
  n : ℕ
  index : Fin m → Fin n
  base : Vec n

structure Add extends Lookup where
  values : Vec m

def lookupEnc : ValueEncoding real Lookup :=
  (encProd indexEnc vectorEnc).comap (fun a => (indices a.index, List.ofFn a.base)) (by
    rintro ⟨m,n,f,x⟩ ⟨m',n',g,y⟩ h
    obtain ⟨u,v⟩ := Prod.mk.inj h
    have hm : m = m' := by simpa [indices] using congrArg List.length u
    have hn : n = n' := by simpa using congrArg List.length v
    subst m' n'
    have fg : f = g := funext fun i => Fin.ext (congrFun (List.ofFn_injective u) i)
    dsimp at v
    rw [fg, List.ofFn_injective v])

def addEnc : ValueEncoding real Add :=
  (encProd vectorEnc lookupEnc).comap (fun a => (List.ofFn a.values, a.toLookup)) (by
    rintro ⟨x,v⟩ ⟨y,u⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h,rfl⟩ := h
    rw [List.ofFn_injective h])

instance : RealEncodable Lookup := ⟨lookupEnc⟩
instance : RealEncodable Add := ⟨addEnc⟩

def gathered (a : Lookup) := List.ofFn (a.base ∘ a.index)
def updated (a : Add) := List.ofFn (scattered a.index a.values a.base)

@[simp] theorem length (a : Lookup) :
    (lookupEnc.encode a).length = a.m+1+(a.n+1) := by
  change (indexEnc.encode (indices a.index) ++ vectorEnc.encode (List.ofFn a.base)).length = _
  rw [List.length_append, index_length, vector_length]

theorem unpack {a : Lookup} (h : OutputsSlice s.mem p (lookupEnc.encode a)) :
    s.mem p = .inl a.m ∧ Indices s (p+1) a.index ∧
      s.mem (p+(a.m+1)) = .inl a.n ∧ Holds s (p+(a.m+1)+1) a.base := by
  obtain ⟨left, right⟩ := MatrixAlgorithms.split (l := indexEnc.encode (indices a.index))
    (r := vectorEnc.encode (List.ofFn a.base)) h
  rw [index_length] at right
  obtain ⟨len, keys⟩ := index_slice.mp left
  exact ⟨len, keys, vector_slice.mp right⟩

def gatherProgram : Block := .seq Vector.pairSetup <| .seq (.op (.const 7 (.word 1))) gather

theorem gather_time : Realizes gatherProgram (entry lookupEnc) (slice 0 vectorEnc) gathered
    (fun a => 9*a.m+9) Vector.vectorFrame := by
  rintro w a _ ⟨wide, fit, rfl⟩
  let s := initial (lookupEnc.encode a)
  have room := fit.1
  rw [length] at room
  have space : 2^8 ≤ (2:ℕ)^w := Nat.pow_le_pow_right (by decide) wide
  have ptr : a.m+2 < 2^w := by
    by_cases h : a.m = 0
    · omega
    · have := (a.index ⟨0,Nat.pos_of_ne_zero h⟩).isLt; omega
  obtain ⟨len, keys, _, x⟩ := unpack (a := a) (initial_slice _)
  rw [zero_add] at x
  have setup := (Vector.header_spec (s := s) rfl len (by omega : a.m+1 < 2^w)).seq
    (exec_wordAdd (dst := 5) (a := 5) (b := 1) (u := a.m+1) (v := 1) rfl rfl ptr)
  have init := exec_word (s := (Vector.prepared s a.m).set 5 (.inl (a.m+2))) (dst := 7)
    (by omega : 1 < 2^w)
  let d := ((Vector.prepared s a.m).set 5 (.inl (a.m+2))).set 7 (.inl 1)
  obtain ⟨t, run, _, data, keep, rest⟩ := gather_spec (s := d) (index := a.index) (x := a.base)
    (p := 1) (q := a.m+2) (r := 1) ⟨rfl,rfl⟩ rfl rfl rfl (by omega : a.m < 2^w)
    (by omega) (by omega) (by omega) (by omega) (by omega) x keys
  refine ⟨t, (setup.within.seq (init.within.seq run.within)).mono (by dsimp; omega),
    vector_result (keep 0 (by decide) |>.trans (show d.regs 0 = .inl 0 from rfl))
      (by omega) ((rest 0 (by omega)).trans len) data, ?_⟩
  intro m hm
  exact (Sum.inl.inj (len.symm.trans hm)) ▸ rest

def scatterSetup : Block :=
  .seq Vector.header <| .seq (.op (.const 6 (.word 1))) <|
  .seq (.op (.alu .wordAdd 7 ![5,1])) <| .seq (.op (.alu .wordAdd 5 ![5,5]))
  (.op (.alu .wordAdd 4 ![5,1]))

/-- Amounts and keys are followed by the destination length word.
The subsequent output cells may be live values or uninitialized. -/
theorem scatterSetup_spec {w : ℕ} (zero : s.regs 0 = .inl 0) (len : s.mem 0 = .inl m)
    (ptr : m+1+(m+1)+1 < 2^w) :
    ∃ e, Exec w scatterSetup s e 8 ∧ Bounds e m ∧ e.regs 4 = .inl (m+1+(m+1)+1) ∧
      e.regs 6 = .inl 1 ∧ e.regs 7 = .inl (m+2) ∧ e.regs 5 = .inl (m+1+(m+1)) ∧ e.mem = s.mem := by
  let p := m+1+(m+1)
  have head := Vector.header_spec (s := s) zero len (by omega : m+1 < 2^w)
  let d := (Vector.prepared s m).set 6 (.inl 1)
  have indexPtr := exec_wordAdd (x := d) (dst := 7) (a := 5) (b := 1)
    (u := m+1) (v := 1) rfl rfl (by omega : m+2 < 2^w)
  let f := d.set 7 (.inl (m+2))
  have out := exec_wordAdd (x := f) (dst := 5) (a := 5) (b := 5)
    (u := m+1) (v := m+1) rfl rfl (by unfold p; omega : p < 2^w)
  have first := exec_wordAdd (x := f.set 5 (.inl p)) (dst := 4) (a := 5) (b := 1)
    (u := p) (v := 1) rfl rfl ptr
  have setup := head.seq ((exec_word (dst := 6) (by omega : 1 < 2^w)).seq
    (indexPtr.seq (out.seq first)))
  let e := (f.set 5 (.inl p)).set 4 (.inl (p+1))
  exact ⟨e,setup,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

def scatterProgram : Block := .seq scatterSetup scatterAdd

theorem scatter_time : Realizes scatterProgram (entry addEnc) (slice 5 vectorEnc) updated
    (fun a => 11*a.m+11) (fun s t => ∀ m n, s.mem 0 = .inl m → s.mem (m+1+(m+1)) = .inl n →
      Outside s t (m+1+(m+1)+1) n) := by
  rintro w a _ ⟨wide, fit, rfl⟩
  let s := initial (addEnc.encode a)
  let p := a.m+1+(a.m+1)
  obtain ⟨left, right⟩ := MatrixAlgorithms.split (l := vectorEnc.encode (List.ofFn a.values))
    (r := lookupEnc.encode a.toLookup) (initial_slice (addEnc.encode a))
  rw [vector_length, zero_add] at right
  obtain ⟨len, v⟩ := vector_slice.mp left
  obtain ⟨_, keys, n, x⟩ := unpack right
  have room := fit.1
  change (vectorEnc.encode (List.ofFn a.values) ++ lookupEnc.encode a.toLookup).length ≤ 2^w at room
  rw [List.length_append, length, vector_length] at room
  have mfit : a.m < 2^w := by omega
  have ptr : p+1 < 2^w := by
    unfold p
    by_cases h : a.m = 0
    · have : (2:ℕ)^8 ≤ 2^w := Nat.pow_le_pow_right (by decide) wide
      omega
    · have := (a.index ⟨0,Nat.pos_of_ne_zero h⟩).isLt; omega
  obtain ⟨e,setup,h,base,values,ids,ret,mem⟩ := scatterSetup_spec (s := s) rfl len ptr
  obtain ⟨t,run,_,data,keep,rest⟩ := scatterAdd_spec (index := a.index) (x := a.base) (v := a.values)
    h base values ids mfit (by unfold p at *; omega) (by omega) (by omega)
    (by omega) (by omega) (fun i => (congrFun mem _).trans (x i))
    (fun i => (congrFun mem _).trans (v i)) (fun i => (congrFun mem _).trans (keys i))
  refine ⟨t,(setup.seq run).within.mono (by dsimp; omega),
    vector_result ((keep 5 (by decide)).trans ret) (by unfold p at *; omega)
      ((rest _ (by omega)).trans ((congrFun mem _).trans n)) data, ?_⟩
  intro m k hm hk
  obtain rfl := Sum.inl.inj (len.symm.trans hm)
  obtain rfl := Sum.inl.inj (n.symm.trans hk)
  exact fun i hi => (rest i hi).trans (congrFun mem i)

theorem gather_work : RealComputableInO gathered (· + 1) Lookup.m :=
  gather_time.work (k := 8) (c := 10) (by decide) (by decide) (by decide)
    (entry_init lookupEnc Lookup.m) (fun _ => by omega)

theorem scatter_work : RealComputableInO updated (· + 1) (fun a => a.m) :=
  scatter_time.work (k := 8) (c := 12) (by decide) (by decide) (by decide)
    (entry_init addEnc (fun a => a.m)) (fun _ => by omega)

end Indexed
end
end MatrixAlgorithms
