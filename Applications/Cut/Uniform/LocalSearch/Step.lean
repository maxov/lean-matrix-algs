import Applications.Cut.Uniform.LocalSearch.Score

/-! Tentatively flip a single bit. Rescore in place and either commit
the new score or undo the flip, including for an invalid trial cut. -/
namespace UniformCut.RAM.Improve
open GraphAlgorithms Cut MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section
variable {n m w i : ℕ} {s : D} {G : GraphAlgorithms.Graph n m} {S : Finset (Fin n)}

def changes (n m : ℕ) := {j : ℕ | m*3+2 ≤ j ∧ j < m*3+2+n}
abbrev Effect (n m : ℕ) := Frame (M := real) (r := 24) {j | j ≠ 14} (changes n m)

structure Live (G : GraphAlgorithms.Graph n m) (S : Finset (Fin n)) (i : ℕ) (best : ℝ)
    (s : D) : Prop extends Ready G S s where
  score : s.regs 12 = .inr best
  idx : s.regs 13 = .inl i

def toggle : Block :=
  .seq (loadAt 9 10 6 13) <| .seq (.op (.const 11 (.rational 1))) <|
  .seq (.op (.alu .sub 9 ![11,9])) (storeAt 9 10 6 13)

theorem toggle_spec {v : ℝ} (h : Live G S i v s) (hi : i < n) (fit : m*3+2+n ≤ 2^w) :
    ∃ t, Exec w toggle s t 6 ∧ Live G (flip S ⟨i,hi⟩) i v t ∧ Effect n m s t := by
  let j : Fin n := ⟨i,hi⟩
  have room : m*3+2+i < 2^w := by omega
  have val : s.mem (m*3+2+i) = .inr (indicator S j) :=
    Scan.cell h.stored ((membership G S).vertex j)
  have load := exec_loadFieldAt (dst := 9) (tmp := 10) h.base h.idx room val
  let d := (((s.set 10 (.inl (m*3+2+i))).set 9 (.inr (indicator S j))).set 11
    (.inr 1)).set 9 (.inr (1-indicator S j))
  have write := exec_storeFieldAt (s := d) (tmp := 10) (base := 6) (index := 13) (src := 9)
    (x := 1-indicator S j) (by exact h.base) (by exact h.idx) room (by decide) rfl
  let t := (d.set 10 (.inl (m*3+2+i))).write (m*3+2+i) (.inr (1-indicator S j))
  have run : Exec w toggle s t 6 :=
    load.seq (thenDo 3 exec_one (thenDo 2 (exec_sub (x := 1) (y := indicator S j) rfl rfl) write))
  have other (k : ℕ) (hk : m*3+2+i ≠ k) : t.mem k = s.mem k := by
    simp [t,Data.write,Ne.symm hk,d,Data.set]
  refine ⟨t,run,⟨⟨?_,h.len,h.one,h.base⟩,h.score,h.idx⟩,
    ⟨by simp only [Set.mem_ofPred_eq,not_not]; rintro j rfl; rfl,fun k hk => other k (by unfold changes at hk; simp at hk; omega)⟩⟩
  obtain ⟨old,vec⟩ := MatrixAlgorithms.split (l := edges G) (r := SideData S) h.stored
  apply joinSlices (l := edges G) (r := SideData (flip S j))
  · exact keepSlice old (fun k hk => other _ (by rw [edge_length] at hk; unfold first at hk; omega))
  rw [edge_length,zero_add] at vec ⊢
  obtain ⟨hd,entries⟩ := vector_slice.mp vec
  apply vector_slice.mpr
  refine ⟨(other _ (by unfold first; omega)).trans hd,?_⟩
  intro k
  rw [flip_entry]
  by_cases e : k = j
  · subst k
    simp [t,Data.write,j,first]
  rw [ite_eq_right e,other _ (by have : k.val ≠ i := fun eq => e (Fin.ext eq); unfold first; omega)]
  exact entries k

def commit : Block := .op (.copy 12 4)
def decideMove : Block :=
  .branch (.test .lt ![8,7]) (.branch (.test .lt ![4,12]) commit toggle) toggle

theorem commit_spec {x : ℝ} (val : s.regs 4 = .inr x) :
    Exec w commit s (s.set 12 (.inr x)) 1 := by
  apply Cslib.Program.Exec.op
  change (Op.copy (M := real) 12 4).eval w s = _
  simp [Op.eval,real,model,admissible,Data.move,val]

theorem decide_spec (hi : i < n) (fit : m*3+2+n ≤ 2^w)
    (h : Live G (flip S ⟨i,hi⟩) i (sparsity G S) s)
    (score : s.regs 4 = .inr (sparsity G (flip S ⟨i,hi⟩)))
    (den : s.regs 7 = .inr (denom (flip S ⟨i,hi⟩))) (zero : s.regs 8 = .inr 0) :
    ∃ t, ExecWithin w decideMove s t 9 ∧
      Live G (step G S i) i (sparsity G (step G S i)) t ∧ Effect n m s t := by
  have ok := lt_eval w zero den
  have improve := lt_eval w score h.score
  obtain ⟨u,undo,old,frame⟩ := toggle_spec h hi fit
  rw [flip_twice] at old
  simp only [step,dite_eq_left hi,prefer]
  split_ifs with p
  · exact ⟨_,⟨3,by decide,.branch_pos (n := 2) (ok.trans (by simp [p.1]))
      (.branch_pos (n := 1) (improve.trans (by simp [p.2])) (commit_spec score))⟩,
      ⟨⟨h.stored,h.len,h.one,h.base⟩,rfl,h.idx⟩,⟨by simp only [Set.mem_ofPred_eq,not_not]; rintro j rfl; rfl,fun _ _ => rfl⟩⟩
  refine ⟨u,?_,old,frame⟩
  by_cases a : 0 < denom (flip S ⟨i,hi⟩)
  · have no := fun b => p ⟨a,b⟩
    exact ⟨9,le_rfl,.branch_pos (n := 8) (ok.trans (by simp [a]))
      (.branch_neg (n := 6) (improve.trans (by simp [le_of_not_gt no])) undo)⟩
  exact ⟨8,by decide,.branch_neg (n := 6) (ok.trans (by simp [a])) undo⟩

end
end UniformCut.RAM.Improve
