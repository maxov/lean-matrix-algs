import RealRAM.FlatCompiler
import MatrixAlgorithms.Banked.VectorAdd
import MatrixAlgorithms.Banked.DenseBilinear

namespace RealRAM.Flat
noncomputable section
variable {w : ℕ} {ext : Bool} {X Y : Type}

def text (p : Code ext 0) := assemble (compile p)

/-- Only in-range cells matter. A completion is tied to the actual
target input, including any arbitrary scratch. -/
def Represents (A : Layout X) (x : X) (m : Store w) :=
  ∃ s, A.holds x s ∧ pack w s = m

def Halts (p : Text) (m t : Store w) (cost : ℕ) :=
  p.length < 2^w ∧ ∃ n pc, n+1 ≤ cost ∧ Steps p (0,m,{}) (pc,t,{}) n ∧
    p[pc]? = some .halt

theorem transfer (p : Code ext 0) (s : Memory)
    (space : (text p).length < 2^w) (peak : (run p emptyEnv s).usage.peakNat < 2^w) :
    Halts (text p) (pack w s) (pack w (run p emptyEnv s).value)
      (3*(run p emptyEnv s).usage.steps+1) := by
  obtain ⟨n,b,path,halt⟩ := assembled (simulation p emptyEnv s {} (fun i => Fin.elim0 i) rfl peak)
  exact ⟨space,n,_,Nat.add_le_add_right b 1,path,halt⟩

theorem linear (p : Code ext 0) :
    ∃ (target : Text) (C D : ℕ), target = text p ∧ 0 < D ∧
    ∀ (s : Memory) (B w : ℕ), (run p emptyEnv s).usage.peakNat ≤ B → D*(B+1) < 2^w →
      Halts target (pack w s) (pack w (run p emptyEnv s).value)
        (C*((run p emptyEnv s).usage.steps+1)) := by
  refine ⟨text p,3,(text p).length+1,rfl,Nat.succ_pos _,?_⟩
  intro s B w pk width
  rw [Nat.succ_mul] at width
  have h := transfer (w := w) p s (by rw [Nat.mul_succ] at width; omega) (by omega)
  obtain ⟨space,n,pc,b,path,stop⟩ := h
  exact ⟨space,n,pc,by omega,path,stop⟩

theorem algorithm {A : Layout X} {B : Layout Y} {R : X → Y → Prop} {T : X → ℕ} {W : Region}
    (a : Algorithm A B R T W ext) (x : X) (m : Store w)
    (h : Represents A x m) (space : (text a.program).length < 2^w)
    (peak : ∀ s, A.holds x s → (run a.program emptyEnv s).usage.peakNat < 2^w) :
    ∃ t y, Halts (text a.program) m t (3*T x+1) ∧ R x y ∧ Represents B y t := by
  obtain ⟨s,hs,rfl⟩ := h
  obtain ⟨⟨_,y,r,out⟩,tm⟩ := a.correct x s hs
  obtain ⟨fit,n,pc,b,path,halt⟩ := transfer a.program s space (peak s hs)
  exact ⟨_,y,⟨fit,n,pc,by omega,path,halt⟩,r,_,out,rfl⟩

theorem wordWidth (D n d B : ℕ) (bound : B+1 ≤ (n+1)^d) :
    D*(B+1) < 2^(Nat.clog 2 (D+1) + d*Nat.clog 2 (n+1)) := by
  rw [pow_add,mul_comm d,pow_mul]
  exact Nat.mul_lt_mul_of_lt_of_le'
    (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by decide) _))
    (bound.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)) (Nat.succ_pos _)

theorem vector (x : PairInput) (m : Store w) (h : Represents VectorAdd.inputs x m)
    (space : max (text VectorAdd.program).length (max x.n 3) < 2^w) :
    ∃ t y, Halts (text VectorAdd.program) m t (3*VectorAdd.budget x+1) ∧
      GraphOf VectorAdd.sum x y ∧ Represents VectorAdd.outputs y t :=
  algorithm VectorAdd.algorithm x m h (max_lt_iff.mp space).1 fun s hs =>
    (VectorAdd.exactRun x s hs).2.2.trans_lt (max_lt_iff.mp space).2

example (s : Memory) :
    nextPC [.op (.lit 8),.halt] (0,pack 3 s,{}) = none := rfl

example (s : Memory) :
    let p : Program := .branch (.eq (.lit 0) (.lit 0)) .skip (.storeNat 0 (.lit 0) (.lit 9999))
    Halts (text p) (pack 5 s) (pack 5 s) 13 :=
  transfer _ s (by decide) (by change 0 < 2^5; decide)

end
end RealRAM.Flat
