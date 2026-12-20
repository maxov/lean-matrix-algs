import MatrixAlgorithms.Banked.Dense
import MatrixAlgorithms.Banked.Sparse
import MatrixAlgorithms.Banked.Dot

/-! A representation-independent client. Scalar banks 0,1,2 hold the
matrix data, x, y. Bank 3 is a live intermediate, bank 4 the answer. -/
namespace RealRAM.Bilinear
open Matrix
noncomputable section

structure Input (F : ℕ → ℕ → Type) where
  rows : ℕ
  cols : ℕ
  data : F rows cols
  x : Vec cols
  y : Vec rows

variable {F : ℕ → ℕ → Type}

/-- The matrix representation can only constrain natural metadata and
scalar bank 0. Both vector encodings are independent of this choice. -/
structure Storage (F : ℕ → ℕ → Type) where
  matrix : ∀ {r c}, F r c → Dense.Mat r c
  cells : ∀ {r c}, F r c → (ℕ → ℕ → ℕ) → (ℕ → ℝ) → Prop
  total : ∀ {r c} (a : F r c), ∃ n v, n 0 0 = r ∧ n 0 1 = c ∧ cells a n v
  unique : ∀ {r c} (a b : F r c) n v, cells a n v → cells b n v → a = b

variable (L : Storage F)

def inputs : Layout (Input F) where
  holds a s := s.nat 0 0 = a.rows ∧ s.nat 0 1 = a.cols ∧ L.cells a.data s.nat (s.scalar 0) ∧
    Holds 1 a.x s ∧ Holds 2 a.y s
  total a := by
    obtain ⟨n,v,hr,hc,h⟩ := L.total a.data
    refine ⟨⟨n, fun b => if b = 0 then v else if b = 1 then pad a.x else pad a.y⟩,
      hr, hc, h, fun i => ?_, fun i => ?_⟩ <;> simp
  unique := by
    rintro ⟨r,c,A,x,y⟩ ⟨r',c',B,u,v⟩ s ⟨hr,hc,ha,hx,hy⟩ ⟨hr',hc',hb,hu,hv⟩
    have er : r = r' := hr.symm.trans hr'
    have ec : c = c' := hc.symm.trans hc'
    subst r' c'
    rw [L.unique A B _ _ ha hb, Holds.unique x u s hx hu, Holds.unique y v s hy hv]

def product (a : Input F) : Packed := ⟨a.rows, L.matrix a.data *ᵥ a.x⟩
def target (a : Input F) := dotProduct a.y (L.matrix a.data *ᵥ a.x)
def arguments (a : Input F) : PairInput := ⟨a.rows, a.y, L.matrix a.data *ᵥ a.x⟩
def writes := Region.union (scalarBank 3) (scalarBank 4)
abbrev MatVec (M : Input F → ℕ) :=
  Algorithm (inputs L) (vectorLayout 3) (GraphOf (product L)) M (scalarBank 3)

variable {M : Input F → ℕ}

/-- The matrix routine preserves y. Its result already has the header
and location the dot product expects. No code is emitted by this view. -/
def prepare (mv : MatVec L M) : Algorithm (inputs L) (pairLayout 2 3 (by decide))
    (GraphOf (arguments L)) M (scalarBank 3) :=
  mv.view _ _ (by
    rintro a _ s t hs fr rfl ht
    refine ⟨_, rfl, ht.1, fun i => ?_, ht.2⟩
    rw [fr.scalar 2 (by simp [scalarBank])]
    exact hs.2.2.2.2 i)

def algorithm (mv : MatVec L M) : Algorithm (inputs L) (scalarLayout 4) (GraphOf (target L))
    (fun a => M a + Dot.budget a.rows) writes :=
  (Dot.algorithm 2 3 4 (by decide) (by decide) (by decide)).comp (prepare L mv)

theorem computable (mv : MatVec L M) :
    ComputableWithin (inputs L) (scalarLayout 4) (GraphOf (target L))
      (fun a => M a + Dot.budget a.rows) := (algorithm L mv).computable

theorem preserves (mv : MatVec L M) (a : Input F) (s : Memory) (hs : (inputs L).holds a s) :
    (inputs L).holds a (run (algorithm L mv).program emptyEnv s).value := by
  have fr := ((algorithm L mv).correct a s hs).1.1
  have hn := funext fun i => fr.nat i (by simp [writes, Region.union, scalarBank])
  change _ = a.rows ∧ _ = a.cols ∧ L.cells _ _ _ ∧ Holds 1 _ _ ∧ Holds 2 _ _
  unfold Holds
  rw [hn, fr.scalar 0 (by simp [writes, Region.union, scalarBank]),
    fr.scalar 1 (by simp [writes, Region.union, scalarBank]),
    fr.scalar 2 (by simp [writes, Region.union, scalarBank])]
  exact hs

def dense : Storage Dense.Mat where
  matrix A := A
  cells A _ v := ∀ j, v j.val = Dense.flat A j
  total {r c} A := ⟨fun _ i => if i = 0 then r else c, pad (Dense.flat A), rfl, rfl, pad_val _⟩
  unique := by
    intro r c A B n v h k
    let s : Memory := ⟨n, fun _ => v⟩
    have a : Holds 0 (Dense.flat A) s := h
    have b : Holds 0 (Dense.flat B) s := k
    exact Matrix.ext fun i j => (Dense.cell a i j).symm.trans (Dense.cell b i j)

structure Entries (r c : ℕ) where
  m : ℕ
  list : COO r c m

def sparse : Storage Entries where
  matrix A := A.list.matrix
  cells A n v := n 0 2 = A.m ∧
    (∀ i : Fin A.m, n 1 i = (A.list.row i).val) ∧
    (∀ i : Fin A.m, n 2 i = (A.list.col i).val) ∧
    ∀ i : Fin A.m, v i = A.list.value i
  total := by
    intro r c A
    let n := fun b i : ℕ =>
      if b = 0 then (if i = 0 then r else if i = 1 then c else A.m)
      else if b = 1 then pad (fun j => (A.list.row j).val) i
      else pad (fun j => (A.list.col j).val) i
    refine ⟨n, pad A.list.value, rfl,rfl,rfl,fun i => ?_,fun i => ?_,pad_val _⟩ <;> simp [n]
  unique := by
    rintro r c ⟨m,⟨ri,ci,v⟩⟩ ⟨l,⟨rj,cj,w⟩⟩ n a ⟨hm,hr,hc,hv⟩ ⟨hl,hr',hc',hw⟩
    have eq : m = l := hm.symm.trans hl
    subst l
    have er : ri = rj := funext fun i => Fin.ext ((hr i).symm.trans (hr' i))
    have ec : ci = cj := funext fun i => Fin.ext ((hc i).symm.trans (hc' i))
    have ev : v = w := funext fun i => (hv i).symm.trans (hw i)
    rw [er,ec,ev]

def sparseCost (a : Input Entries) := (3 + a.rows * 5) + (3 + a.data.m * 15)

def sparseMV : MatVec sparse sparseCost where
  program := COO.mul 0 1 2 0 1 3 false
  correct := by
    rintro a s ⟨hr,hc,⟨hm,ri,ci,v⟩,hx,_⟩
    have h : a.data.list.Stored 0 1 1 2 0 s := ⟨hr,hc,hm,ri,ci,v⟩
    obtain ⟨⟨f,out⟩,tm⟩ := COO.mul_spec (out := 3) h hx (by decide) (by decide) false s rfl
    exact ⟨⟨f.frame, _, rfl, (congrFun (congrFun f.nat 0) 0).trans hr, out⟩, tm⟩

def sparseAlgorithm := algorithm sparse sparseMV

theorem sparse_linear (L : Filter (Input Entries)) :
    ComputableInO (inputs sparse) (scalarLayout 4) (GraphOf (target sparse)) L
      (fun a => a.data.m + a.rows + 1) :=
  sparseAlgorithm.computable.bigO L _ 17 (fun a => by unfold sparseCost Dot.budget; omega)

end
end RealRAM.Bilinear
