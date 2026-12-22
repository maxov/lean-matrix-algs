import Algorithms.Graph.Sweep.Score

namespace GraphAlgorithms.Sweep
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section
variable {n m w i j k p : ℕ} {G : Graph n m} {x : Vec n} {π : Order n} {s d t : D}

theorem Result.answer (space : Space w n m) (h : Result G x s) :
    ∃ S, Optimal G x S ∧ slice 19 vectorEnc w (List.ofFn (Cut.indicator S)) s := by
  obtain ⟨S,best,ans⟩ := h.chosen
  have room := space.2
  have off := positions (n := n) (m := m)
  exact ⟨S,best,vector_result h.ptr (by omega : out n m+n < 2^w) h.head ans⟩

abbrev enc : ValueEncoding real EnergyInput := HasValueEncoding.encoding

def valid (a : EnergyInput) := ∃ i j, a.x i < a.x j

def ready : Rep real 24 EnergyInput := fun w a s =>
  Space w a.n a.m ∧ s = initial a.cells

def correct (a : EnergyInput) (v : List ℝ) :=
  ∃ S, Optimal a.graph a.x S ∧ v = List.ofFn (Cut.indicator S)

def scoredCorrect (a : EnergyInput) (y : List ℝ × Cut.Score) :=
  ∃ S, Optimal a.graph a.x S ∧ y = (List.ofFn (Cut.indicator S),Cut.score a.graph S)

def cost (a : EnergyInput) := a.m + a.n*Nat.log 2 a.n

def width (a : EnergyInput) (w : ℕ) := Cslib.WordRAM.logWidth 10 (a.n+a.m) ≤ w

theorem entry_width (a : EnergyInput) (w : ℕ) (wide : width a w) :
    ready w a (initial a.cells) := by
  have small : Cslib.WordRAM.logWidth 8 (a.n+a.m) ≤ w :=
    (Nat.mul_le_mul_right _ (show 8 ≤ 10 by decide)).trans wide
  have ⟨hw,room⟩ := space_of_width small
  have off := positions (n := a.n) (m := a.m)
  exact ⟨⟨hw,by omega⟩,rfl⟩

theorem bound (a : EnergyInput) (ok : valid a) : scoredTime a.n a.m+1 ≤ 200*cost a := by
  obtain ⟨i,j,lt⟩ := ok
  have ne : i ≠ j := fun e => (ne_of_lt lt) (congrArg a.x e)
  have size : 2 ≤ a.n := by omega
  have le : a.n ≤ a.n*Nat.log 2 a.n :=
    Nat.le_mul_of_pos_right a.n (Nat.log_pos (by decide : 1 < 2) size)
  unfold scoredTime time cost
  omega

theorem scan_linear {α : Type} (L : Filter α) (v e : α → ℕ) :
    Asymptotics.IsBigO L (fun a => (scanTime (v a) (e a) : ℝ))
      (fun a => ((v a+e a+1 : ℕ) : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (52 : ℝ)
  filter_upwards with a
  simp only [Real.norm_natCast]
  exact_mod_cast (show scanTime (v a) (e a) ≤ 52*(v a+e a+1) by unfold scanTime; omega)

theorem growth (L : Filter EnergyInput) (ok : ∀ᶠ a in L, valid a) :
    Asymptotics.IsBigO L (fun a => (time a.n a.m : ℝ)) (fun a => (cost a : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (200 : ℝ)
  filter_upwards [ok] with a ha
  simp only [Real.norm_natCast]
  have := bound a ha
  unfold scoredTime at this
  exact_mod_cast (show time a.n a.m ≤ 200*cost a by omega)

private theorem workOf {β : Type} {code : Block} {ret : Reg} {output : ValueEncoding real β}
    {R : EnergyInput → β → Prop} {T : ℕ → ℕ → ℕ}
    (pc : code.size < 2^10)
    (limit : ∀ n m, T n m ≤ scoredTime n m)
    (run : ∀ (a : EnergyInput) w (s : D), valid a → Space w a.n a.m →
      OutputsSlice s.mem 0 a.cells → ∃ y t, R a y ∧ ExecWithin w code s t (T a.n a.m) ∧
        slice ret output w y t ∧ Outside s t (scores a.m) (5*a.n+2)) :
    UniformSearchComputableInO enc output valid R cost id width := by
  have solves : Solves code ready (slice ret output) valid R (fun a => T a.n a.m)
      (fun s t => ∃ a : EnergyInput, s = initial a.cells ∧
        Outside s t (scores a.m) (5*a.n+2)) := by
    apply Solves.of_runs
    · exact fun a _ => ⟨_,_,entry_width a _ le_rfl⟩
    · exact fun _ _ _ _ _ a b => a.2.trans b.2.symm
    · rintro a ok w _ ⟨space,rfl⟩
      obtain ⟨_,_,res,exec,ans,frame⟩ := run a w _ ok space (initial_slice _)
      exact ⟨_,_,res,exec,ans,a,rfl,frame⟩
  apply solves.workAt (extent := fun a => a.n+a.m) (c := 200) (k := 10) pc (by decide)
  · exact fun a w _ h _ => entry_width a w h
  · exact fun a ok => (Nat.add_le_add_right (limit a.n a.m) 1).trans (bound a ok)

theorem work : UniformSearchComputableInO enc vectorEnc valid correct cost id width := by
  apply workOf (code := program) (ret := 19) (T := time) (by decide)
    (fun n m => by unfold scoredTime; omega)
  intro a w s ok space cells
  obtain ⟨t,run,h,rest⟩ := program_spec (G := a.graph) (x := a.x) ok space cells
  obtain ⟨S,best,ans⟩ := h.answer space
  have off := positions (n := a.n) (m := a.m)
  exact ⟨_,_,⟨S,best,rfl⟩,run,ans,fun j hj => rest j (by omega)⟩

theorem scored_work :
    UniformSearchComputableInO enc scoredEnc valid scoredCorrect cost id width := by
  apply workOf (code := scored) (ret := 20) (T := scoredTime) (by decide) (fun _ _ => le_rfl)
  intro a w s ok space cells
  obtain ⟨t,run,rest,S,best,_,ans⟩ := scored_spec (G := a.graph) (x := a.x) ok space cells
  exact ⟨_,_,⟨S,best,rfl⟩,run,ans,rest⟩


end
end GraphAlgorithms.Sweep
