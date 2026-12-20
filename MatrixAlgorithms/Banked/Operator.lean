import MatrixAlgorithms.Banked.DenseBilinear
import RealRAM.Reusable

namespace RealRAM
open Matrix Bilinear
noncomputable section
abbrev Family := ℕ → ℕ → Type
variable {F G : Family} {w r c n : ℕ}

/-- Direct operators. Only the destination can be written, even temporarily.
The input and the pricing function may depend on the runtime query. -/
structure Operator (F : Family) (w : ℕ) where
  storage : Storage F
  code : ℕ → ℕ → Program
  cost : ∀ {r c}, F r c → Vec c → ℕ
  writes : ∀ x y b, (code x y).writes b → b = .scalar y
  call : ∀ {r c src dst} (a : F r c) (x : Vec c) (s : Memory),
    w ≠ dst → src ≠ dst → s.nat 0 0 = r → s.nat 0 1 = c →
    storage.cells a s.nat (s.scalar w) → Holds src x s →
    Hoare (code src dst) (· = s)
      (fun t => ScalarFrame dst s t ∧ Holds dst (storage.matrix a *ᵥ x) t) (cost a x)

namespace Operator

def action (A : Operator F w) (a : F r c) : Vec c →ₗ[ℝ] Vec r :=
  { toFun := fun x => A.storage.matrix a *ᵥ x
    map_add' := fun _ _ => Matrix.mulVec_add _ _ _
    map_smul' := fun _ _ => Matrix.mulVec_smul _ _ _ }

def dense (w : ℕ) : Operator Dense.Mat w where
  storage := Bilinear.dense
  code := denseAt w
  cost {r c} _ _ := 3 + r * (3 + (3 + c * 17) + 2)
  writes := by simp [denseAt,rowAt,accumulateAt,Code.writes,Region.union,scalarBank]
  call a x s hw hx hr hc m v := denseAt_spec hw hx ⟨_,_,a,x,0⟩ s hr hc m v

def sparse (w : ℕ) : Operator Entries w where
  storage := Bilinear.sparse
  code x y := COO.mul 0 1 2 w x y false
  cost {r _} a _ := 3 + r * 5 + (3 + a.m * 15)
  writes := by simp [COO.mul,zeros,tabulate,scatter,Code.writes,Region.union,scalarBank]
  call a x s hw hx hr hc m v :=
    COO.mul_spec (A := a.list) (cols := 1) ⟨hr,hc,m.1,m.2.1,m.2.2.1,m.2.2.2⟩ v hw hx false

structure Diag (r c : ℕ) where
  square : r = c
  values : Vec r

def diagStore : Storage Diag where
  matrix {r c} a := a.square ▸ (diagonal a.values : Dense.Mat r r)
  cells a _ v := ∀ i, v i.val = a.values i
  total {r c} a := ⟨fun _ _ => r,pad a.values,rfl,a.square,pad_val _⟩
  unique := by
    rintro r c ⟨h,x⟩ ⟨k,y⟩ _ v hx hy
    have e : x = y := funext fun i => (hx i).symm.trans (hy i)
    subst y
    rfl

def diag (w : ℕ) : Operator Diag w where
  storage := diagStore
  code x y := tabulate (.load 0 (.lit 0)) y (.mul (.load w (.index 0)) (.load x (.index 0)))
  cost {r _} _ _ := 3 + r * 9
  writes := by simp [tabulate,Code.writes,scalarBank]
  call := by
    rintro r c src dst ⟨rfl,d⟩ x s _ _ hr _ m v
    refine tabulate_spec emptyEnv s _ _ _ (diagonal d *ᵥ x) hr ?_
    intro i t f e
    rw [mulVec_diagonal]
    exact congrArg₂ (· * ·) ((f.cell i e w).trans (m i)) ((f.cell i e src).trans (v i))

abbrev IdData (r c : ℕ) := PLift (r = c)

def identity (w : ℕ) : Operator IdData w where
  storage := {
    matrix := fun {r _} h => h.down ▸ (1 : Dense.Mat r r)
    cells := fun _ _ _ => True
    total := fun {r _} h => ⟨fun _ _ => r,0,rfl,h.down,trivial⟩
    unique := fun _ _ _ _ _ _ => Subsingleton.elim _ _ }
  code x y := tabulate (.load 0 (.lit 0)) y (.load x (.index 0))
  cost {r _} _ _ := 3 + r * 6
  writes := by simp [tabulate,Code.writes,scalarBank]
  call := by
    rintro r c src dst ⟨rfl⟩ x s _ _ hr _ _ v
    change Hoare _ _ (fun t => ScalarFrame dst s t ∧ Holds dst ((1 : Dense.Mat r r) *ᵥ x) t) _
    rw [one_mulVec]
    exact tabulate_spec emptyEnv s _ _ _ x hr fun i _ f e => (f.cell i e src).trans (v i)

def matVec (A : Operator F 0) : MatVec A.storage (fun a => A.cost a.data a.x) where
  program := A.code 1 3
  correct := by
    rintro a s ⟨hr,hc,m,x,_⟩
    obtain ⟨⟨f,v⟩,tm⟩ := A.call (src := 1) (dst := 3) a.data a.x s (by decide)
      (by decide) hr hc m x s rfl
    exact ⟨⟨f.frame, _, rfl, (congrFun (congrFun f.nat 0) 0).trans hr, v⟩, tm⟩

def bilinear (A : Operator F 0) := Bilinear.algorithm A.storage A.matVec

end Operator
end
end RealRAM
