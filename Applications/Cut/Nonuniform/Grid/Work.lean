import Applications.Cut.Nonuniform.Grid.Value

/-! A quadratic bound in the number of vertices. The mesh length is
stored as a rational, and never enters the memory or work bound. -/
namespace SC.Compressed
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)

def program : Block := .seq header (.seq evaluate (.op (.store 0 9)))
def initial (a : Input) : Scores.State :=
  (State.initList (M := Q) (.inl 0) (encoding.encode a)).data

def start : Rep Q 28 Input := fun w a s =>
  Cslib.WordRAM.logWidth 8 a.n ≤ w ∧ s = initial a

theorem pc : program.size < 2^8 := by decide

theorem time (n : ℕ) : 8+(cost n+1)+1 = 16*n^2+21*n+14 := by unfold cost; ring

theorem realizes :
    Realizes program start (slice 0 Rational.scalar) answer
      (fun a => 8+(cost a.n+1)) (fun _ _ => True) := by
  rintro w a s ⟨width,rfl⟩
  have fit := (MatrixAlgorithms.space_of_width width).2
  obtain ⟨u,head,h,base⟩ := header_spec (w := w) (s := initial a) a rfl
    (State.outputsSlice_initList (M := Q) (r := 28) (.inl 0) _ rfl) (by omega)
  obtain ⟨v,run,val⟩ := evaluate_spec h
  have f := Frame.scratch run {3,9,10,11,12,13,14,15,16,17} (by decide)
  obtain ⟨d,store,out,_⟩ := storeScalar (K := ℚ) (r := 28) (less := fun x y => some (decide (x < y)))
    0 9 w (answer a) v ⟨(f.reg 0 (by decide)).trans base,val⟩
  exact ⟨d,head.within.seq (run.seq store),out,trivial⟩

theorem work : UniformComputableInOLogWord encoding Rational.scalar answer Input.n (fun n => n^2+1) :=
  realizes.work (by decide) pc (by decide : 0 < 37) (fun _ _ hw _ => ⟨hw,rfl⟩)
    (fun a => by rw [time]; nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) a.n])

theorem execute (a : Input) {w : ℕ} (hw : Cslib.WordRAM.logWidth 8 a.n ≤ w) :
    ∃ z, ExecutesSlice w (program.program 0) (.initList (.inl 0) (encoding.encode a))
      (Rational.scalar.encode (answer a)) z ∧ z ≤ 16*a.n^2+21*a.n+14 := by
  rw [← time]
  exact realizes.executesSlice (a := a) (s := initial a) ⟨hw,rfl⟩
    (pc.trans_le (Nat.pow_le_pow_right (by decide) (MatrixAlgorithms.space_of_width hw).1))

theorem fast_run {n m w : ℕ} (d : Fin n → Fin n → ℚ) (r : ℚ) (v : Fin n → ℚ) (x : Fin n)
    (a : Input) (h : a = ⟨m,n,fastIndex d x r m,fun z => rationalMean (fastInner d z r) v⟩)
    (hw : Cslib.WordRAM.logWidth 8 n ≤ w) :
    ∃ z, ExecutesSlice w (program.program 0) (.initList (.inl 0) (encoding.encode a))
      (Rational.scalar.encode (fastScore d r m v x)) z ∧ z ≤ 16*n^2+21*n+14 := by
  subst a
  rw [← fast]
  exact execute _ hw

end SC.Compressed
