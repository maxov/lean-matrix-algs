import Algorithms.Matrix.Vector.Theory
import Algorithms.Matrix.Vector.Dot

/-! The first vector doubles as the destination. The second input is either a vector
of the same length or a single scalar. Both layouts use Frontier product encodings. -/
namespace MatrixAlgorithms.Vector
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

def pairEnc (K : Type := ℝ) [Field K] [LinearOrder K] : ValueEncoding (ordered K) (PairInput K) :=
  (encProd (encList encField) (encList encField)).comap (fun a => (List.ofFn a.x, List.ofFn a.y)) (by
    rintro ⟨n,x,y⟩ ⟨m,z,t⟩ e
    obtain ⟨h,k⟩ := Prod.mk.inj e
    have hn : n = m := by simpa using congrArg List.length h
    subst m
    dsimp only at h k
    rw [List.ofFn_injective h, List.ofFn_injective k])

def scaleEnc : ValueEncoding real ScaleInput :=
  (encProd vectorEnc encReal).comap (fun a => (List.ofFn a.x, a.c)) (by
    rintro ⟨n,x,c⟩ ⟨m,z,b⟩ e
    obtain ⟨h,k⟩ := Prod.mk.inj e
    have hn : n = m := by simpa using congrArg List.length h
    subst m
    dsimp only at h k
    rw [List.ofFn_injective h, k])

instance instRealEncodablePairInputReal : RealEncodable PairInput := ⟨pairEnc⟩
instance instRealEncodableScaleInput : RealEncodable ScaleInput := ⟨scaleEnc⟩

def header : Block :=
  .seq (.op (.load 2 0)) <| .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.const 4 (.word 1))) (.op (.alu .wordAdd 5 ![2,1]))

def pairSetup : Block := .seq header (.op (.alu .wordAdd 5 ![5,1]))
def scaleSetup : Block := .seq header (.op (.load 7 5))

variable {w n : ℕ} {s : D}

def prepared (s : D) (n : ℕ) :=
  (((s.set 2 (.inl n)).set 1 (.inl 1)).set 4 (.inl 1)).set 5 (.inl (n+1))

theorem header_spec (addr : s.regs 0 = .inl 0) (len : s.mem 0 = .inl n)
    (room : n+1 < 2^w) : Exec w header s (prepared s n) 4 := by
  have fit : n < 2^w := by omega
  have one : 1 < 2^w := by omega
  have read := exec_read (dst := 2) addr len (Nat.two_pow_pos w) (decide_eq_true fit)
  exact read.seq ((exec_word (dst := 1) one).seq ((exec_word (dst := 4) one).seq
    (exec_wordAdd (dst := 5) (a := 2) (b := 1) (u := n) (v := 1) rfl rfl room)))

structure Ready (w : ℕ) (n : ℕ) (x : Vec n) (s : D) : Prop extends Bounds s n where
  zero : s.regs 0 = .inl 0
  left : s.regs 4 = .inl 1
  length : s.mem 0 = .inl n
  values : Holds s 1 x
  room : n+1 < 2^w

def pairReady : Rep real 24 PairInput := fun w a s =>
  Ready w a.n a.x s ∧ s.regs 5 = .inl (a.n+2) ∧ Holds s (a.n+2) a.y ∧ a.n+2+a.n ≤ 2^w

def scaleReady : Rep real 24 ScaleInput := fun w a s =>
  Ready w a.n a.x s ∧ s.regs 7 = .inr a.c

/-- The input pair is a prefix. The machine never relies on an empty suffix
or on the initial contents of registers other than the zero pointer. -/
theorem pair_setup {a : PairInput} (zero : s.regs 0 = .inl 0)
    (h : OutputsSlice s.mem 0 (pairEnc.encode a))
    (wide : 8 ≤ w) (size : (pairEnc.encode a).length ≤ 2^w) :
    ∃ d, Exec w pairSetup s d 5 ∧ pairReady w a d ∧ d.mem = s.mem := by
  change (vectorEnc.encode (List.ofFn a.x) ++ vectorEnc.encode (List.ofFn a.y)).length ≤ 2 ^ w at size
  rw [List.length_append, vector_length, vector_length] at size
  have big : (2:ℕ)^8 ≤ 2^w := Nat.pow_le_pow_right (by decide) wide
  have room : a.n+2 < 2^w := by omega
  obtain ⟨hx, hy⟩ := MatrixAlgorithms.split
    (l := vectorEnc.encode (List.ofFn a.x)) (r := vectorEnc.encode (List.ofFn a.y)) h
  rw [vector_length, zero_add] at hy
  obtain ⟨len, x⟩ := vector_slice.mp hx
  have setup := header_spec zero len (by omega : a.n+1 < 2^w)
  have run := setup.seq (exec_wordAdd (dst := 5) (a := 5) (b := 1) (u := a.n+1) (v := 1)
    rfl rfl room)
  refine ⟨_, run, ?_, rfl⟩
  exact ⟨⟨⟨rfl, rfl⟩, zero, rfl, len, x, by omega⟩,
    rfl, (vector_slice.mp hy).2, by change a.n+2+a.n ≤ 2^w; omega⟩

theorem pair_start : Realizes pairSetup (entry pairEnc) pairReady id (fun _ => 5)
    (Frame Set.univ ∅) := by
  rintro w a _ ⟨wide, fit, rfl⟩
  obtain ⟨d,run,ready,mem⟩ := pair_setup (a := a) rfl (initial_slice _) wide fit.1
  exact ⟨d,run.within,ready,⟨by simp,fun i _ => congrFun mem i⟩⟩

theorem scale_start : Realizes scaleSetup (entry scaleEnc) scaleReady id (fun _ => 5)
    (Frame Set.univ ∅) := by
  rintro w a _ ⟨_, fit, rfl⟩
  have size := fit.1
  change (vectorEnc.encode (List.ofFn a.x) ++ encReal.encode a.c).length ≤ 2 ^ w at size
  rw [List.length_append, vector_length, encField_encode, List.length_singleton] at size
  have room : a.n+1 < 2^w := size
  obtain ⟨hx, hc⟩ := MatrixAlgorithms.split
    (l := vectorEnc.encode (List.ofFn a.x)) (r := encReal.encode a.c)
    (initial_slice (scaleEnc.encode a))
  rw [vector_length, zero_add, encField_encode, outputsSlice_cons] at hc
  obtain ⟨len, x⟩ := vector_slice.mp hx
  have setup := header_spec rfl len room
  have run := setup.seq (exec_read (addr := 5) (dst := 7) (v := .inr a.c)
    rfl (by exact hc.1) room rfl)
  refine ⟨_, run.within, ?_, Frame.of_no_store run.within (by simp [header])⟩
  exact ⟨⟨⟨rfl, rfl⟩, rfl, rfl, len, x, room⟩, rfl⟩

end
end MatrixAlgorithms.Vector
