import RealRAM.Cut
import RealRAM.Examples

/-! Evaluate the capacity, balance and expansion of a nontrivial cut.
The membership vector is the input. There is no separate edge mask. -/
namespace RealRAM.Cut
noncomputable section
open Finset
variable {n m : ℕ}

structure Score where
  boundary : ℝ
  size : ℕ
  ratio : ℝ

def score (G : Graph n m) (S : Finset (Fin n)) : Score :=
  ⟨capacity G S, balance S, expansion G S⟩

def output : Rep Score := fun z t =>
  t.real 2 0 = z.boundary ∧ t.real 3 0 = z.size ∧ t.real 4 0 = z.ratio

theorem output_unique : Unambiguous output := by
  rintro ⟨u,a,x⟩ ⟨v,b,y⟩ s ⟨h₁,h₂,h₃⟩ ⟨g₁,g₂,g₃⟩
  have hu : u = v := h₁.symm.trans g₁
  have ha : a = b := Nat.cast_injective (R := ℝ) (h₂.symm.trans g₂)
  have hx : x = y := h₃.symm.trans g₃
  simp [hu,ha,hx]

def finish : Cmd :=
  .store 3 (.lit 0) (.min (.load 3 (.lit 0)) (.sub (.cast (header 0)) (.load 3 (.lit 0)))) ;;
  .store 4 (.lit 0) (.div (.load 2 (.lit 0)) (.load 3 (.lit 0)))

def evaluate :=
  Graph.quadratic 1 2 ;; reduceSum (header 0) 3 (.load 1 idx) ;; finish

def time (n m : ℕ) := 31 + n*9 + m*25

theorem finish_spec (G : Graph n m) (S : Finset (Fin n)) :
    Triple finish (fun s => s.nat 0 0 = n ∧ s.real 2 0 = capacity G S ∧ s.real 3 0 = S.card)
      (output (score G S)) 19 := by
  rintro s ⟨hn,hc,hs⟩
  have hle : S.card ≤ n := by simpa using S.card_le_univ
  have hb : min (s.real 3 0) ((s.nat 0 0 : ℝ) - s.real 3 0) = (balance S : ℝ) := by
    rw [hn, hs, balance, Nat.cast_min, Nat.cast_sub hle]
  refine ⟨?_, le_rfl⟩
  let t := s.write 3 0 (min (s.real 3 0) ((s.nat 0 0 : ℝ) - s.real 3 0))
  change output (score G S) (t.write 4 0 (t.real 2 0 / t.real 3 0))
  simp [output, score, t, Mem.write, hc, hb, expansion]

/-- The score is written beside the membership vector, so callers can
return the cut itself and can reuse the graph without reloading it. -/
theorem evaluate_keep (G : Graph n m) (S : Finset (Fin n)) :
    Triple evaluate (fun s => G.Stored s ∧ Holds 1 (indicator S) s)
      (fun t => G.Stored t ∧ Holds 1 (indicator S) t ∧ output (score G S) t) (time n m) := by
  apply liftTriple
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
    ⟨by rw [hu.nat,nt], by rw [hu.real 2 (by decide),h], card⟩
  have gv := (g.keep f (by decide)).keep hu (by decide)
  have xv := hu.keep (by decide) (f.keep (by decide) x)
  refine ⟨⟨?_, ?_, result.1⟩, result.2⟩
  · exact ⟨gv.vertices, gv.edges, gv.src, gv.dst,
      fun i => by simpa [finish, Cmd.run, Mem.write] using gv.weight i⟩
  · intro i
    simpa [finish, Cmd.run, Mem.write] using xv i

theorem evaluate_spec (G : Graph n m) (S : Finset (Fin n)) :
    Triple evaluate (fun s => G.Stored s ∧ Holds 1 (indicator S) s)
      (output (score G S)) (time n m) :=
  (evaluate_keep G S).post fun _ h => h.2.2

/-- The mathematical problem excludes empty and full sets. This keeps the
denominator positive even though division is total in the machine. -/
structure Instance where
  n : ℕ
  m : ℕ
  graph : Graph n m
  side : Finset (Fin n)
  valid : Valid side

def layout : Rep Instance := fun a s =>
  a.graph.Stored s ∧ Holds 1 (indicator a.side) s

theorem total (a : Instance) : ∃ s, layout a s := by
  obtain ⟨s,g,x,_⟩ := SystemInput.total ⟨a.n,a.m,a.graph,indicator a.side,0⟩
  exact ⟨s,g,x⟩

theorem denominator_pos (a : Instance) : 0 < (score a.graph a.side).size :=
  (balance_pos _).mpr a.valid

theorem score_time : ComputableInTime layout output (fun a => score a.graph a.side)
    (fun a => time a.n a.m) :=
  computable_iff.mpr ⟨total, output_unique, evaluate, fun a => evaluate_spec a.graph a.side⟩

theorem score_linear (L : Filter Instance) :
    ComputableInO layout output (fun a => score a.graph a.side) L (fun a => a.m + a.n) := by
  apply score_time.bigO L _ 40
  intro a
  have := a.valid.1
  have := a.valid.2
  unfold time
  omega

end
end RealRAM.Cut
