import NonuniformCut.MeshHeader

/-! Compute a complete compressed grid score. The mesh and largest
entry index affect time only through their logarithms. -/
namespace SC.MeshRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q ArrayAt Block)
open MatrixAlgorithms.Dense

variable {n w : ℕ} {s a b : Scores.State} {d : Fin n → Fin n → ℚ} {v : Fin n → ℚ}
    {r : ℚ} {x : Fin n}

def program : Block :=
  .seq header <| .seq setup <| .seq build <| .seq Compressed.evaluate (.op (.store 0 9))

def answer (a : Input) := fastScore a.d a.r (mesh a.d a.r) a.v a.x

def initial (a : Input) : Scores.State :=
  (State.initList (M := Q) (.inl 0) (encoding.encode a)).data

def entry : Rep Q 28 Input := fun w a s =>
  Cslib.WordRAM.logWidth 8 (a.n*a.n) ≤ w ∧ s = initial a

def budget (a : Input) :=
  17+(setupCost a.d a.r+(buildCost a.d a.r a.x+(Compressed.cost a.n+1)))

def size (a : Input) := a.n*a.n+Nat.clog 2 (mesh a.d a.r)+a.n*levels a.d a.r a.x

theorem time (a : Input) : budget a+1 = 39*a.n^2+57*a.n+43+
    11*Nat.clog 2 (mesh a.d a.r)+11*a.n*levels a.d a.r a.x := by
  unfold budget setupCost round buildCost indexCost meanCost Compressed.cost
  ring

theorem bound (a : Input) : budget a+1 ≤ 96*(size a+1) := by
  rw [time,size]
  nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) a.n]

theorem pc : program.size < 2^8 := by decide

theorem realizes :
    Realizes program entry (slice 0 Rational.scalar) answer budget (fun _ _ => True) := by
  rintro w a s ⟨width,rfl⟩
  have room := (MatrixAlgorithms.space_of_width width).2
  have fit : inner a.n+a.n < 2^w := by
    unfold inner keys table
    nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) a.n]
  obtain ⟨u,head,h⟩ := header_spec (s := initial a) a rfl
    (State.outputsSlice_initList (M := Q) (r := 28) (.inl 0) _ rfl) fit
  obtain ⟨b,prepare,live⟩ := setup_spec h
  obtain ⟨c,make,zero,data⟩ := build_spec live
  obtain ⟨e,run,out⟩ := Compressed.evaluate_spec data
  unfold positions means at out
  rw [Compressed.fast] at out
  have fr := Frame.scratch run {3,9,10,11,12,13,14,15,16,17} (by decide)
  obtain ⟨t,store,val,_⟩ := storeScalar (K := ℚ) (r := 28) (less := fun x y => some (decide (x < y)))
    0 9 w (answer a) e ⟨(fr.reg 0 (by decide)).trans zero,out⟩
  exact ⟨_,head.within.seq (prepare.seq (make.seq (run.seq store))),val,trivial⟩

theorem execute (a : Input) (hw : Cslib.WordRAM.logWidth 8 (a.n*a.n) ≤ w) :
    ∃ t, ExecutesSlice w (program.program 0) (.initList (.inl 0) (encoding.encode a))
      (Rational.scalar.encode (answer a)) t ∧ t ≤ budget a+1 :=
  realizes.executesSlice (s := initial a) (a := a) ⟨hw,rfl⟩
    (pc.trans_le (Nat.pow_le_pow_right (by decide) (MatrixAlgorithms.space_of_width hw).1))

theorem work :
    UniformComputableInOLogWord encoding Rational.scalar answer size (·+1) := by
  apply realizes.work (by decide) pc (by decide : 0 < 96) _ bound
  intro a w hw _
  change Cslib.WordRAM.logWidth 8 (size a) ≤ w at hw
  exact ⟨le_trans (Nat.mul_le_mul_left _
    (Nat.succ_le_succ (Nat.log_mono_right (by unfold size; omega)))) hw,rfl⟩

end SC.MeshRAM
