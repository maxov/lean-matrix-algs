import GraphAlgorithms.Banked.Cut

/-! Evaluate the capacity, balance and expansion of a nontrivial cut.
The membership vector is the input. There is no separate edge mask. -/
namespace RealRAM.Cut
noncomputable section
open Finset
variable {n m : ℕ}

def output (z : Score) (t : Memory) :=
  t.scalar 2 0 = z.boundary ∧ t.scalar 3 0 = z.size ∧ t.scalar 4 0 = z.ratio

def finish : Extended 0 :=
  .store 3 (.lit 0) (.min (.load 3 (.lit 0)) (.sub (.cast (header 0)) (.load 3 (.lit 0)))) ;;
  .store 4 (.lit 0) (.div (.load 2 (.lit 0)) (.load 3 (.lit 0)))

def evaluate :=
  Graph.quadratic 1 2 ;; reduceSum (header 0) 3 (.load 1 idx) ;; finish

def time (n m : ℕ) := 31 + n*9 + m*25

theorem finish_spec (G : Graph n m) (S : Finset (Fin n)) :
    Hoare finish (fun s => s.nat 0 0 = n ∧ s.scalar 2 0 = capacity G S ∧ s.scalar 3 0 = S.card)
      (output (score G S)) 19 := by
  rintro s ⟨hn,hc,hs⟩
  have hle : S.card ≤ n := by simpa using S.card_le_univ
  have hb : min (s.scalar 3 0) ((s.nat 0 0 : ℝ) - s.scalar 3 0) = (balance S : ℝ) := by
    rw [hn, hs, balance, Nat.cast_min, Nat.cast_sub hle]
  refine ⟨?_, le_rfl⟩
  let t := s.write 3 0 (min (s.scalar 3 0) ((s.nat 0 0 : ℝ) - s.scalar 3 0))
  change output (score G S) (t.write 4 0 (t.scalar 2 0 / t.scalar 3 0))
  simp [output, score, t, Memory.write, hc, hb, expansion]

/-- The score is written beside the membership vector, so callers can
return the cut itself and can reuse the graph without reloading it. -/
theorem evaluate_keep (G : Graph n m) (S : Finset (Fin n)) :
    Hoare evaluate (fun s => G.Stored s ∧ Holds 1 (indicator S) s)
      (fun t => G.Stored t ∧ Holds 1 (indicator S) t ∧ output (score G S) t) (time n m) := by
  apply liftHoare
  rintro s ⟨g, x⟩
  rw [show time n m = (3 + (3 + m*25)) + ((3 + (3 + n*9)) + 19) by unfold time; omega]
  apply (Graph.quadratic_spec (out := 2) g (by decide) (by decide) x).bind
  rintro t ⟨f,h⟩
  rw [energy_eq_capacity] at h
  have nt : t.nat 0 0 = n := by rw [f.nat,g.vertices]
  apply (reduce_spec t (header 0) 3 (.load 1 idx) (indicator S)
    (fun u hu => show u.nat 0 0 = _ by rw [hu.nat,nt])
    (fun i _ hu => hu.keep (by decide) (f.keep (by decide) x) i)).bind
  rintro u ⟨hu, card⟩
  rw [sum_indicator] at card
  rintro v rfl
  have result := finish_spec G S v
    ⟨by rw [hu.nat,nt], by rw [hu.scalar 2 (by decide),h], card⟩
  have gv := (g.keep f (by decide)).keep hu (by decide)
  have xv := hu.keep (by decide) (f.keep (by decide) x)
  refine ⟨⟨?_, ?_, result.1⟩, result.2⟩
  · exact ⟨gv.vertices, gv.edges, gv.src, gv.dst,
      fun i => by simpa [finish, Code.run, NatExpr.eval, ScalarExpr.eval, Test.eval, Usage.append, Memory.write] using gv.weight i⟩
  · intro i
    simpa [finish, Code.run, NatExpr.eval, ScalarExpr.eval, Test.eval, Usage.append, Memory.write] using xv i

theorem evaluate_spec (G : Graph n m) (S : Finset (Fin n)) :
    Hoare evaluate (fun s => G.Stored s ∧ Holds 1 (indicator S) s)
      (output (score G S)) (time n m) :=
  (evaluate_keep G S).post fun _ h => h.2.2

end
end RealRAM.Cut
