import GraphAlgorithms.Banked.SparseSolve

/-! Timing without a spectral hypothesis. Even if some pivot is zero,
all passes have fixed loop counts. These bounds use the machine's total
real division and make no accuracy claim about such a run. -/
namespace MatrixAlgorithms.SparseFactor
open RealRAM
noncomputable section
variable {n m p q : ℕ} {G : Graph n m} {d b : Vec n} {s : Memory}

private theorem pass_cost (a b : BankId) (k : NatExpr 1 true) (count : s.nat 0 3 = q) :
    Hoare (pass a b k) (· = s) (ScalarFrame 7 s) (passTime q k) := by
  unfold passTime
  apply Hoare.loop_const (header 3) q (fun _ => ScalarFrame 7 s)
  · rintro t rfl
    exact ⟨count, ScalarFrame.refl _ _⟩
  intro i _ t f
  exact ⟨f.write _ _,le_rfl⟩

private def readVec (n a : ℕ) (s : Memory) : Vec n := fun i => s.scalar a i

private theorem correction_cost (count : s.nat 0 3 = q) (dim : s.nat 0 0 = n) :
    Hoare correction (· = s) (ScalarFrame 7 s) (correctionTime n q) := by
  apply (pass_cost 3 4 idx count).bind
  intro t f
  apply (zip_spec t .div 7 1 7 (readVec n 7 t) (readVec n 1 t)
    (by rw [f.nat,dim]) (fun _ => rfl) (fun _ => rfl)).bind
  rintro u ⟨g,_⟩
  apply (pass_cost 4 3 reverseIdx (s := u) (q := q) (by rw [g.nat,f.nat,count])).post
  exact fun _ h => (f.trans g).trans h

private def sized (G : Graph n m) (d b : Vec n) (q : ℕ) : Assertion :=
  fun s => Input G d b s ∧ s.nat 0 3 = q

private theorem body_cost (G : Graph n m) (d b : Vec n) (q : ℕ) :
    Hoare body (sized G d b q) (sized G d b q) (stepTime n m q) := by
  apply liftHoare
  rintro s ⟨h,count⟩
  apply (residual_spec h (x := readVec n 6 s) (fun _ => rfl)).bind
  rintro t ⟨f,_⟩
  have ht := h.keep f (by decide)
  apply (correction_cost (s := t) (q := q) (by rw [f.nat,count]) ht.graph.vertices).bind
  intro u g
  have hu := ht.keep g (by decide)
  apply (sub_spec u 6 7 6 (readVec n 6 u) (readVec n 7 u) hu.graph.vertices
    (fun _ => rfl) (fun _ => rfl)).post
  rintro v ⟨j,_⟩
  exact ⟨hu.keep j (by decide),by rw [j.nat,g.nat,f.nat,count]⟩

theorem raw_query (h : Input G d b s) (prec : s.nat 0 2 = p) (count : s.nat 0 3 = q) :
    Hoare program (· = s) (Input G d b) (time n m q p) := by
  rw [show time n m q p = (3 + n*5) + (5 + 4*p*(stepTime n m q + 2)) by
    unfold time stepTime correctionTime Graph.lapTime
    ring]
  apply (zeros_spec s (header 0) 6 h.graph.vertices).bind
  rintro t ⟨f,_⟩
  have loop : Hoare (Code.times (.mul (.lit 4) (header 2)) body) (· = t)
      (sized G d b q) (5 + 4*p*(stepTime n m q + 2)) := by
    apply Hoare.times _ (4*p) (fun _ => sized G d b q) (stepTime n m q)
    · rintro u rfl
      refine ⟨?_,h.keep f (by decide),by rw [f.nat,count]⟩
      change 4 * u.nat 0 2 = _
      rw [f.nat,prec]
    exact fun _ _ => body_cost G d b q
  exact loop.post fun _ h => h.1

end
end MatrixAlgorithms.SparseFactor
