import MatrixAlgorithms.Banked.Clients
import MatrixAlgorithms.Banked.FlatBilinear

namespace RealRAM.Richardson
noncomputable section
open Flat

variable {F : Family} {S : System F Operator.Diag} {z : Input F Operator.Diag}

private theorem tailPeak (s : Memory) (n : ℕ) (hn : s.nat 0 0 = n) :
    (run (Body.minus.zip 2 3 6 3 ;; (Operator.diag 5).code 3 4 ;;
      Body.axpy.zip 1 4 6 1) emptyEnv s).usage.peakNat ≤ max n 6 := by
  have scalar (p : Program) (h : ∀ b, ¬ p.writes (.nat b)) (t : Memory) :
      (run p emptyEnv t).value.nat = t.nat :=
    funext fun b => (Code.frame p _ t).nat b (h b)
  let t := (run (Body.minus.zip 2 3 6 3) emptyEnv s).value
  let u := (run ((Operator.diag 5).code 3 4) emptyEnv t).value
  have ht : t.nat 0 0 = n := by
    unfold t
    rw [scalar _ (by simp [Body.zip,tabulate,Code.writes,scalarBank]),hn]
  have hu : u.nat 0 0 = n := by
    unfold u
    rw [scalar _ (by simp [Operator.diag,tabulate,Code.writes,scalarBank]),ht]
  apply max_le _ (max_le _ _)
  · apply scalarLoop (.load 0 (.lit 0)) _ emptyEnv s n (max n 6) hn (by simp [NatExpr.peak,NatExpr.read,hn])
      (by simp [Code.writes,scalarBank])
    intro i hi _ _
    change max (max i (max (max 2 i) (max 3 i))) 3 ≤ max n 6
    omega
  · apply scalarLoop (.load 0 (.lit 0)) _ emptyEnv t n (max n 6) ht (by simp [NatExpr.peak,NatExpr.read,ht])
      (by simp [Code.writes,scalarBank])
    intro i hi _ _
    change max (max i (max (max 5 i) (max 3 i))) 4 ≤ max n 6
    omega
  apply scalarLoop (.load 0 (.lit 0)) _ emptyEnv u n (max n 6) hu (by simp [NatExpr.peak,NatExpr.read,hu])
    (by simp [Code.writes,scalarBank])
  intro i hi _ _
  change max (max i (max (max 1 i) (max (max 6 0) (max 4 i)))) 1 ≤ max n 6
  omega

/-- An operator peak valid on all compatible states suffices for the
allocated solver. The input dimensions and k are read from the header. -/
theorem solverPeak (s : Memory) (h : (inputs S).holds z s)
    (diag : S.B = Operator.diag 5) (M : ℕ)
    (bound : ∀ t, Fixed S z t → (run (S.A.code 1 3) emptyEnv t).usage.peakNat ≤ M) :
    (run (Clients.solver S).impl.program emptyEnv s).usage.peakNat ≤ max M (max z.k (max z.n 6)) := by
  apply Triple.loop_peak (P := (· = s)) (body := Code.block (body S (allocate true)))
    (.load 0 (.lit 3)) z.k _ (fun _ _ t => Fixed S z t) _ _ s rfl
  · rintro _ rfl
    exact ⟨h.1.count,by simp only [NatExpr.peak,NatExpr.read,h.1.count]; omega,h.1⟩
  intro _ _ _ _ t ht
  have input : (inputs S).holds {z with x := fun i => t.scalar 1 i} t :=
    ⟨⟨ht.rows,ht.cols,ht.count,ht.mat,ht.pre,ht.rhs,ht.rate⟩,fun _ => rfl⟩
  obtain ⟨⟨_,_,rfl,out⟩,_⟩ := (update S (allocate true)).impl.correct _ _ input
  have u := out.1
  refine ⟨⟨u.rows,u.cols,u.count,u.mat,u.pre,u.rhs,u.rate⟩,?_⟩
  change (run (body S (allocate true)) emptyEnv t).usage.peakNat ≤ _
  have ht' : (run (S.A.code 1 3) emptyEnv t).value.nat 0 0 = z.n := by
    rw [(Code.frame _ _ _).nat 0 (fun hv => by have := S.A.writes _ _ _ hv; contradiction),ht.rows]
  rw [body,diag]
  apply max_le ((bound t ht).trans (le_max_left _ _))
  exact (tailPeak _ _ ht').trans (le_max_of_le_right (le_max_of_le_right le_rfl))

theorem densePeak (z : Input Dense.Mat Operator.Diag) (s : Memory)
    (h : (inputs denseSystem).holds z s) :
    (run (Clients.solver denseSystem).impl.program emptyEnv s).usage.peakNat ≤
      max (z.n*z.n+z.n+z.n+4) (max z.k (max z.n 6)) := by
  apply solverPeak s h rfl
  intro t ht
  have g := Flat.dense_bound ⟨z.n,z.n,z.a,fun i => t.scalar 1 i,fun i => t.scalar 2 i⟩ t
    ⟨ht.rows,ht.cols,ht.mat,fun _ => rfl,fun _ => rfl⟩
  exact (max_le_iff.mp g).1

theorem sparsePeak (z : Input Bilinear.Entries Operator.Diag) (s : Memory)
    (h : (inputs sparseSystem).holds z s) :
    (run (Clients.solver sparseSystem).impl.program emptyEnv s).usage.peakNat ≤
      max (z.a.m+z.n+z.n+4) (max z.k (max z.n 6)) := by
  apply solverPeak s h rfl
  intro t ht
  have g := Flat.sparse_bound ⟨z.n,z.n,z.a,fun i => t.scalar 1 i,fun i => t.scalar 2 i⟩ t
    ⟨ht.rows,ht.cols,ht.mat,fun _ => rfl,fun _ => rfl⟩
  exact (max_le_iff.mp g).1

variable {w : ℕ}

theorem denseFlat (z : Input Dense.Mat Operator.Diag) (m : Store w)
    (h : Represents (inputs denseSystem) z m)
    (space : (text (Clients.solver denseSystem).impl.program).length < 2^w)
    (width : max (z.n*z.n+z.n+z.n+4) (max z.k (max z.n 6)) < 2^w) :
    ∃ t y, Halts (text (Clients.solver denseSystem).impl.program) m t (3*denseTime z+1) ∧
      GraphOf (solve denseSystem) z y ∧ Represents outputs y t :=
  Flat.algorithm ((Clients.solver denseSystem).impl.mono (T' := denseTime)
    (fun x => envelope denseSystem x _ _ (fun _ _ => le_rfl) (fun _ _ => le_rfl)))
    z m h space fun s hs => (densePeak z s hs).trans_lt width

theorem sparseFlat (z : Input Bilinear.Entries Operator.Diag) (m : Store w)
    (h : Represents (inputs sparseSystem) z m)
    (space : (text (Clients.solver sparseSystem).impl.program).length < 2^w)
    (width : max (z.a.m+z.n+z.n+4) (max z.k (max z.n 6)) < 2^w) :
    ∃ t y, Halts (text (Clients.solver sparseSystem).impl.program) m t (3*sparseTime z+1) ∧
      GraphOf (solve sparseSystem) z y ∧ Represents outputs y t :=
  Flat.algorithm ((Clients.solver sparseSystem).impl.mono (T' := sparseTime)
    (fun x => envelope sparseSystem x _ _ (fun _ _ => le_rfl) (fun _ _ => le_rfl)))
    z m h space fun s hs => (sparsePeak z s hs).trans_lt width

end
end RealRAM.Richardson
