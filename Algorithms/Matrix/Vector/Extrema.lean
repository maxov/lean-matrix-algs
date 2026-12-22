import Algorithms.Matrix.Vector.Total

/-! Extremal values of a nonempty array. Read the first entry once and
start the comparison loop at index one. -/
namespace MatrixAlgorithms
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
namespace Kernel

variable {n w p : ℕ} {s : D} {x : Vec (n+1)}

def extremum (choose : Block) : Block :=
  .seq (.op (.load 11 4)) <| .seq (.op (.const 3 (.word 1))) <|
  .loop (belowLength 3 2) <| .seq (loadAt 8 10 4 3)
    (.seq choose (.op (.alu .wordAdd 3 ![3,1])))

private structure Best (s : D) (x : Vec (n+1)) (R : ℝ → ℝ → Prop) (k : ℕ) (d : D) : Prop where
  keep : Keep s d
  mem : d.mem = s.mem
  idx : d.regs 3 = .inl k
  best : ∃ y ∈ Set.range x, d.regs 11 = .inr y ∧ ∀ j : Fin (n+1), j.val < k → R (x j) y

theorem extremum_spec {choose : Block} (op : ℝ → ℝ → ℝ) (R : ℝ → ℝ → Prop)
    (step : ∀ (d : D) u v, d.regs 11 = .inr u → d.regs 8 = .inr v →
      ∃ e, Exec w choose d e 2 ∧ e.regs 11 = .inr (op u v) ∧ Frame {11} ∅ d e)
    (refl : ∀ a, R a a) (pick : ∀ u v, op u v = u ∨ op u v = v)
    (right : ∀ u v, R v (op u v)) (extend : ∀ z u v, R z u → R z (op u v))
    (head : Bounds s (n+1)) (base : s.regs 4 = .inl p)
    (fit : n+1 < 2^w) (room : p+(n+1) ≤ 2^w) (data : Holds s p x) :
    ∃ t y, ExecWithin w (extremum choose) s t (7*n+4) ∧ t.regs 11 = .inr y ∧
      y ∈ Set.range x ∧ (∀ j, R (x j) y) ∧ Keep s t ∧ t.mem = s.mem := by
  have load := exec_read (dst := 11) base (data 0) (by omega : p < 2^w) rfl
  let u := (s.set 11 (.inr (x 0))).set 3 (.inl 1)
  have start : Best s x R 1 u := by
    refine ⟨?_, rfl, rfl, x 0, ⟨0,rfl⟩, rfl, ?_⟩
    · intro l hl
      obtain ⟨h3, _, _, _, h11⟩ := protected_ne hl
      simp [u, Data.set, h3, h11]
    · intro j hj
      rw [show j = 0 from Fin.ext (by change j.val = 0; omega)]
      exact refl _
  let body : Block := .seq (loadAt 8 10 4 3) (.seq choose (.op (.alu .wordAdd 3 ![3,1])))
  have next (i : ℕ) (d : D) (h : Best s x R i d) (hi : i < n+1) :
      ∃ e, ExecWithin w body d e 5 ∧ Best s x R (i+1) e := by
    let j : Fin (n+1) := ⟨i,hi⟩
    obtain ⟨y, member, acc, bound⟩ := h.best
    let a := (d.set 10 (.inl (p+i))).set 8 (.inr (x j))
    have read := exec_loadFieldAt (dst := 8) (tmp := 10) ((h.keep 4 (by decide)).trans base)
      h.idx (by omega : p+i < 2^w) ((congrFun h.mem _).trans (data j))
    obtain ⟨b, run, result, frame⟩ := step a y (x j) acc rfl
    have index : b.regs 3 = .inl i := (frame.reg 3 (by decide)).trans h.idx
    have one : b.regs 1 = .inl 1 :=
      (frame.reg 1 (by decide)).trans ((h.keep 1 (by decide)).trans head.one)
    have inc := exec_wordAdd (dst := 3) index one (by omega : i+1 < 2^w)
    refine ⟨_, (read.seq (run.seq inc)).within, ?_, frame.mem_eq.trans h.mem, rfl,
      op y (x j), ?_, result, ?_⟩
    · intro l hl
      obtain ⟨h3, h8, _, h10, h11⟩ := protected_ne hl
      refine (Function.update_of_ne h3 _ _).trans ((frame.reg _ h11).trans ?_)
      simp [a, Data.set, h8, h10, h.keep l hl]
    · rcases pick y (x j) with eq|eq
      · exact eq.symm ▸ member
      · exact ⟨j,eq.symm⟩
    · intro k hk
      by_cases eq : k = j
      · rw [eq]; exact right _ _
      · have : k.val ≠ i := fun e => eq (Fin.ext e)
        exact extend _ _ _ (bound k (by omega))
  obtain ⟨t, loop, h⟩ := scanFrom 3 2 fit (show 1 ≤ n+1 by omega) (Best s x R)
    (fun _ _ h => ⟨h.idx, (h.keep 2 (by decide)).trans head.len⟩) start next
  obtain ⟨y, mem, acc, bound⟩ := h.best
  exact ⟨t, y, (load.within.seq ((exec_word (by omega : 1 < 2^w)).within.seq loop)).mono
    (by omega), acc, mem, fun j => bound j j.isLt, h.keep, h.mem⟩

theorem maximum_spec (head : Bounds s (n+1)) (base : s.regs 4 = .inl p)
    (fit : n+1 < 2^w) (room : p+(n+1) ≤ 2^w) (data : Holds s p x) :
    ∃ t y, ExecWithin w (extremum (takeMax 11 8)) s t (7*n+4) ∧ t.regs 11 = .inr y ∧
      IsGreatest (Set.range x) y ∧ Keep s t ∧ t.mem = s.mem := by
  obtain ⟨t, y, run, acc, member, bound, keep, mem⟩ := extremum_spec
    (choose := takeMax 11 8) max (· ≤ ·) (fun _ _ _ hx hy => takeMax_spec w hx hy)
    le_refl max_choice le_max_right (fun _ _ _ h => h.trans (le_max_left _ _))
    head base fit room data
  exact ⟨t,y,run,acc,⟨member,by rintro _ ⟨i,rfl⟩; exact bound i⟩,keep,mem⟩

theorem minimum_spec (head : Bounds s (n+1)) (base : s.regs 4 = .inl p)
    (fit : n+1 < 2^w) (room : p+(n+1) ≤ 2^w) (data : Holds s p x) :
    ∃ t y, ExecWithin w (extremum (takeMin 11 8)) s t (7*n+4) ∧ t.regs 11 = .inr y ∧
      IsLeast (Set.range x) y ∧ Keep s t ∧ t.mem = s.mem := by
  obtain ⟨t, y, run, acc, member, bound, keep, mem⟩ := extremum_spec
    (choose := takeMin 11 8) min (· ≥ ·) (fun _ _ _ hx hy => takeMin_spec w hx hy)
    le_refl min_choice min_le_right (fun _ _ _ h => (min_le_left _ _).trans h)
    head base fit room data
  exact ⟨t,y,run,acc,⟨member,by rintro _ ⟨i,rfl⟩; exact bound i⟩,keep,mem⟩

end Kernel

namespace Extrema
open Kernel MatrixAlgorithms.Vector

structure Input where
  n : ℕ
  x : Vec (n+1)

def enc : ValueEncoding real Input :=
  vectorEnc.comap (fun a => List.ofFn a.x) (by
    rintro ⟨n,x⟩ ⟨m,y⟩ h
    have eq : n = m := by simpa using congrArg List.length h
    subst m
    dsimp only at h
    rw [List.ofFn_injective h])

instance : RealEncodable Input := ⟨enc⟩

def size (a : Input) := a.n+1
def maximum (a : Input) := sSup (Set.range a.x)
def minimum (a : Input) := sInf (Set.range a.x)

theorem maximum_time : Realizes (scalarProgram 11 (extremum (takeMax 11 8))) (entry enc)
    (slice 0 encReal) maximum (fun a => 7*a.n+8) (Frame Set.univ {0}) := by
  apply reduction_time 11 (cost := fun a => 7*a.n+4) size Input.x (fun _ => rfl)
  intro a w s head base fit room data
  obtain ⟨t,y,run,acc,best,keep,mem⟩ := maximum_spec head base fit room data
  exact ⟨t,run,by rw [maximum, best.csSup_eq]; exact acc,keep,mem⟩

theorem minimum_time : Realizes (scalarProgram 11 (extremum (takeMin 11 8))) (entry enc)
    (slice 0 encReal) minimum (fun a => 7*a.n+8) (Frame Set.univ {0}) := by
  apply reduction_time 11 (cost := fun a => 7*a.n+4) size Input.x (fun _ => rfl)
  intro a w s head base fit room data
  obtain ⟨t,y,run,acc,best,keep,mem⟩ := minimum_spec head base fit room data
  exact ⟨t,run,by rw [minimum, best.csInf_eq]; exact acc,keep,mem⟩

theorem maximum_work : RealComputableInO maximum (· + 1) size :=
  maximum_time.work (k := 8) (c := 7) (by decide) (by decide) (by decide)
    (entry_init enc size) (fun _ => by unfold size; omega)

theorem minimum_work : RealComputableInO minimum (· + 1) size :=
  minimum_time.work (k := 8) (c := 7) (by decide) (by decide) (by decide)
    (entry_init enc size) (fun _ => by unfold size; omega)

end Extrema
end
end MatrixAlgorithms
