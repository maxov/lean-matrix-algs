import Algorithms.Graph.MaxFlow.Settings
import Algorithms.Graph.FairFlow.WriteHeader
import Computation.Algebraic.SetSlice

/-!
# Construct solver arguments on the RAM

Use the level-table writer for layout and dimension arithmetic. Install the
five tolerance-dependent fields from the result of the scale computation.
-/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.Setup
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Balance LevelOrder
variable {w n m k b p r T M : ℕ} {δ c ε : ℝ} {s : Machine} {xs : Cells}

def put (p : ℕ) (src : Fin 88) : Workspace.Program :=
  .seq (.op (.const 0 (.word p))) (.op (.store 0 src))

private theorem put_spec (i : ℕ) {src : Fin 88} {x : ℝ}
    (data : OutputsSlice s.mem p xs) (h : Settings r T M δ c s)
    (value : s.regs src = .inr x) (ne : src ≠ 0) (fit : p+i < 2^w) :
    ∃ t, Exec w (put (p+i) src) s t 2 ∧ OutputsSlice t.mem p (xs.set i (.inr x)) ∧
      Settings r T M δ c t ∧ ∀ j, j < p → t.mem j = s.mem j := by
  let d := s.set 0 (.inl (p+i))
  have read : d.regs src = .inr x := by simp [d,Data.set,ne,value]
  have store := Exec.store (k := w) (x := d) (addr := 0) (src := src) (a := p+i)
    (by simp [d,Data.set,real,model,address,fit]) (by rw [read]; rfl)
  refine ⟨_,(exec_word fit).seq store,?_,⟨h.rate,h.rounds,h.factor,h.tolerance,h.steps⟩,?_⟩
  · rw [read]
    exact setSlice data _ _
  exact fun j hj => Function.update_of_ne (by omega : j ≠ p+i) _ _

private theorem install_eq (n m k b T M : ℕ) (δ c : ℝ) :
    (((((header n m k 1 b 1 (↑(0:ℚ)) (↑(0:ℚ))).set 39 (.inr (Balance.rate T))).set
      40 (.inr (roundCount (k*n*2) T))).set 44 (.inr c)).set 51 (.inr (2*δ))).set 62 (.inr M) =
      header n m k T b M δ c := by
  apply List.ext_getElem
  · simp only [List.length_set,header,List.length_ofFn]
  intro i _ hi
  simp only [header,List.length_ofFn] at hi
  simp only [List.getElem_set,header,List.getElem_ofFn,registers]
  by_cases lo : i < 32
  · simp only [ite_eq_left lo, ite_eq_right (show 62 ≠ i by omega), ite_eq_right (show 51 ≠ i by omega),
      ite_eq_right (show 44 ≠ i by omega), ite_eq_right (show 40 ≠ i by omega), ite_eq_right (show 39 ≠ i by omega)]
  interval_cases i <;> rfl

def install (p : ℕ) : Workspace.Program :=
  .seq (put (p+39) 11) <| .seq (put (p+40) 12) <| .seq (put (p+44) 13) <|
  .seq (put (p+51) 14) (put (p+62) 6)

private theorem install_spec
    (data : OutputsSlice s.mem p (header n m k 1 b 1 (↑(0:ℚ)) (↑(0:ℚ))))
    (h : Settings (k*n*2) T M δ c s) (fit : p+64 < 2^w) :
    ∃ t, Exec w (install p) s t 10 ∧ OutputsSlice t.mem p (header n m k T b M δ c) ∧
      ∀ j, j < p → t.mem j = s.mem j := by
  obtain ⟨a,g₁,x₁,h₁,m₁⟩ := put_spec 39 data h h.rate (by decide) (by omega : p+39 < 2^w)
  obtain ⟨d,g₂,x₂,h₂,m₂⟩ := put_spec 40 x₁ h₁ h₁.rounds (by decide) (by omega : p+40 < 2^w)
  obtain ⟨e,g₃,x₃,h₃,m₃⟩ := put_spec 44 x₂ h₂ h₂.factor (by decide) (by omega : p+44 < 2^w)
  obtain ⟨f,g₄,x₄,h₄,m₄⟩ := put_spec 51 x₃ h₃ h₃.tolerance (by decide) (by omega : p+51 < 2^w)
  obtain ⟨t,g₅,x₅,_,m₅⟩ := put_spec 62 x₄ h₄ h₄.steps (by decide) (by omega : p+62 < 2^w)
  rw [install_eq] at x₅
  exact ⟨_,g₁.seq (g₂.seq (g₃.seq (g₄.seq g₅))),x₅,fun j hj =>
    (m₅ _ hj).trans ((m₄ _ hj).trans ((m₃ _ hj).trans ((m₂ _ hj).trans (m₁ _ hj))))⟩

def init (n m k p : ℕ) : Code real 11 :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.const 2 (.word n))) <|
  .seq (.op (.const 3 (.word m))) <| .seq (.op (.const 4 (.word k))) (.op (.const 8 (.word p)))

def layout (n m b p : ℕ) : Workspace.Program :=
  Registers.rename (Registers.initial (by decide : 11 ≤ 88))
    (.seq (init n m (b+1) p) (writeHeader 1 b 1 0 0))

private theorem layout_spec (s : Machine) (pos : 0 < n) (lo : 24 ≤ p)
    (room : p+Segment.space (pitch n m (b+1)) ≤ 2^w)
    (ok : Record.Valid w (header n m (b+1) 1 b 1 (↑(0:ℚ)) (↑(0:ℚ)))) :
    ∃ t, ExecWithin w (layout n m b p) s t (5+(4*orderDepth ((b+1)*n*2)+2188)) ∧
      OutputsSlice t.mem p (header n m (b+1) 1 b 1 (↑(0:ℚ)) (↑(0:ℚ))) ∧
      ∀ j, j < p → t.mem j = s.mem j := by
  let f := Registers.initial (by decide : 11 ≤ 88)
  let d := Registers.view f s
  let e := ((((d.set 1 (.inl 1)).set 2 (.inl n)).set 3 (.inl m)).set 4
    (.inl (b+1))).set 8 (.inl p)
  have start : Exec w (init n m (b+1) p) d e 5 := by
    have bound := Segment.fit (pitch n m (b+1))
    have := Nat.le_mul_of_pos_right (b+1) pos
    unfold Segment.space at room
    unfold pitch stride LevelOrder.records at bound room
    have vert : n ≤ (b+1)*n := Nat.le_mul_of_pos_left _ (by omega)
    unfold init
    exact thenDo 4 (exec_word (by omega : 1 < 2^w)) <| thenDo 3 (exec_word (by omega : n < 2^w)) <|
      thenDo 2 (exec_word (by omega : m < 2^w)) <| thenDo 1 (exec_word (by omega : b+1 < 2^w)) <|
      exec_word (by omega : p < 2^w)
  have cnt : Counts e n m (b+1) := ⟨rfl,rfl,rfl,rfl⟩
  have eq : p-24+24 = p := by omega
  obtain ⟨t,go,out,_,_,_,frame⟩ := writeHeader_spec (p := p-24) cnt pos (by omega)
    (by omega) (by rw [eq]; rfl) ok
  rw [eq] at out frame
  exact ⟨_,Registers.within f (start.within.seq go),out,fun j hj => frame j (.inl hj)⟩

def configure (n m b p q : ℕ) : Workspace.Program :=
  .seq (layout n m b p) (.seq (compute q b ((b+1)*n*2)) (install p))

def configTime (n b : ℕ) (ε : ℝ) :=
  (5+(4*orderDepth ((b+1)*n*2)+2188))+(4*exponent ε+26+10)

theorem configure_spec {q : ℕ} (pos : 0 < n) (bp : 0 < b) (lo : 24 ≤ p)
    (room : p+Segment.space (pitch n m (b+1)) ≤ 2^w)
    (ok : Record.Valid w (header n m (b+1) 1 b 1 (↑(0:ℚ)) (↑(0:ℚ))))
    (early : q < p) (input : s.mem q = .inr ε) (ep : 0 < ε) :
    let y := inverse ε
    ∃ t, ExecWithin w (configure n m b p q) s t (configTime n b ε) ∧
      OutputsSlice t.mem p (header n m (b+1) (lengthScale b y) b (stages b y)
        (1/(precision b y:ℝ)) (1+ε)) ∧ ∀ j, j < p → t.mem j = s.mem j := by
  obtain ⟨a,run,data,mem⟩ := layout_spec s pos lo room ok
  unfold Segment.space at room
  have := Segment.fit (pitch n m (b+1))
  obtain ⟨d,computeRun,h,md⟩ := compute_spec ep bp (by omega : q < 2^w)
    ((mem _ early).trans input) ((b+1)*n*2)
  rw [← md] at data
  obtain ⟨t,go,out,mt⟩ := install_spec data h (by omega : p+64 < 2^w)
  exact ⟨_,run.seq (computeRun.within.seq go.within),out,fun j hj =>
    (mt j hj).trans ((congrFun md j).trans (mem j hj))⟩

end GraphAlgorithms.Congestion.Network.MaxFlow.Setup
