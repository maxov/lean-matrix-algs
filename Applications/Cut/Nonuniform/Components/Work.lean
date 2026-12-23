import Applications.Cut.Nonuniform.Components.Find
import Algorithms.Matrix.Elimination.Inverse

/-! Free cuts need only the two weight arrays. Using the same input layout
as the sweep with an empty trial table shares all pointer setup. -/
namespace SC.Scores.Component
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic SC.Component
open MatrixAlgorithms.Dense

variable {n w r : ℕ} {s d : State} {C D : Fin n → Fin n → ℚ} {S : Finset (Fin n)}

structure Request where
  n : ℕ
  C : Fin n → Fin n → ℚ
  D : Fin n → Fin n → ℚ

def emptyTrials (a : Request) : Input := ⟨0,a.n,a.C,a.D,0⟩

def encoding : ValueEncoding Q Request :=
  input.comap emptyTrials (by
    rintro ⟨n,C,D⟩ ⟨m,A,B⟩ h
    have : n = m := congrArg Input.n h
    subst m
    simp [emptyTrials] at h
    rw [h.1,h.2])

theorem selected_empty : selected C D = ∅ ↔ freeCut C D = none := by
  rw [selected]
  cases e : freeCut C D with
  | none => simp
  | some S =>
    have pos := (freeCut_some e).1
    have ne : S ≠ ∅ := by rintro rfl; simp [rationalCutCost] at pos
    simp [ne]

def answer (a : Request) := List.ofFn (indicator (selected a.C a.D))

def program : Block :=
  .seq setup <| .seq (.op (.copy 4 22)) <| .seq (.op (.const 9 (.rational 1))) (.seq search output)

def budget (n : ℕ) := 10+(1+(1+(searchCost n+outputCost n)))

theorem time (n : ℕ) : budget n+1 = 19*n^4+18*n^3+10*n^2+38*n+24 := by
  unfold budget searchCost weighCost buildCost floodCost passCost outputCost
  ring

theorem bound (n : ℕ) : budget n+1 ≤ 85*(n^4+1) := by
  rw [time]
  by_cases h : n = 0
  · simp [h]
  have h₁ := Nat.le_self_pow (by decide : 4 ≠ 0) n
  have h₂ := Nat.pow_le_pow_right (show 0 < n by omega) (by decide : 2 ≤ 4)
  have h₃ := Nat.pow_le_pow_right (show 0 < n by omega) (by decide : 3 ≤ 4)
  omega

theorem pc : program.size < 2^8 := by decide

def initial (a : Request) : State :=
  (Cslib.GenericRAM.State.initList (M := Q) (.inl 0) (encoding.encode a)).data

def start : Rep Q 28 Request := fun w a s =>
  Cslib.WordRAM.logWidth 8 a.n ≤ w ∧ s = initial a

theorem realizes :
    Realizes program start (slice 26 Rational.vector) answer
      (fun a => budget a.n) (fun _ _ => True) := by
  rintro w a s ⟨width,rfl⟩
  have room : scores a.n + a.n < 2^w := by
    unfold scores second
    nlinarith [MatrixAlgorithms.Elimination.square_space width]
  have fit : a.n < 2^w := by omega
  obtain ⟨u,init,h,_⟩ := setup_spec (s := initial a) (emptyTrials a) rfl
    (Cslib.GenericRAM.State.outputsSlice_initList (M := Q) (r := 28) (.inl 0) _ rfl)
    (by change scores a.n+0*a.n < 2^w; rw [zero_mul]; omega) (Nat.two_pow_pos _) fit
  have ptr := exec_copy (dst := 4) h.base (show scores a.n < 2^w by omega)
  let b := u.set 4 (.inl (scores a.n))
  have unit := exec_one (s := b) (w := w) (dst := 9)
  have u₁ := h.toWeights.keep (Frame.set u 4 (.inl (scores a.n))) (by decide)
  have layout : Layout (b.set 9 (.inr 1)) w (scores a.n) a.C a.D :=
    ⟨u₁.keep (Frame.set ..) (by decide),
      h.control,rfl,h.zero,rfl,le_rfl,room⟩
  obtain ⟨v,loop,live,win⟩ := search_spec layout
  obtain ⟨d,run,out⟩ := output_spec win live.base live.one live.size live.zero fit
  exact ⟨d,init.within.seq (ptr.within.seq (unit.within.seq (loop.seq run))),out,trivial⟩

theorem work : UniformComputableInOLogWord encoding Rational.vector answer Request.n
    (fun n => n^4+1) :=
  realizes.work (by decide) pc (by decide : 0 < 85) (fun _ _ hw _ => ⟨hw,rfl⟩)
    (fun a => bound a.n)

theorem execute (a : Request) (hw : Cslib.WordRAM.logWidth 8 a.n ≤ w) :
    ∃ k, ExecutesSlice w (program.program 26) (.initList (.inl 0) (encoding.encode a))
      (Rational.vector.encode (answer a)) k ∧ k ≤ budget a.n+1 :=
  realizes.executesSlice (a := a) (s := initial a) ⟨hw,rfl⟩
    (pc.trans_le (Nat.pow_le_pow_right (by decide) (MatrixAlgorithms.space_of_width hw).1))

end SC.Scores.Component
