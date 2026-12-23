import Algorithms.Solvers.Factorization.Correction
import Algorithms.Matrix.Operator.Family

/-! Sparse factors as direct linear operators. The ordered edits and
pivots are stored once. An in-place query consumes the residual. The
operator interface first copies the residual into the result buffer. -/
namespace MatrixAlgorithms.SparseFactor
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel Operator
noncomputable section

variable {n p q u w : ℕ} {s : D}

def runLinear (l : List (Edit n)) : Vec n →ₗ[ℝ] Vec n where
  toFun := run l
  map_add' x y := by
    induction l generalizing x y with
    | nil => rfl
    | cons e l ih =>
      change run l (e.apply (x+y)) = run l (e.apply x) + run l (e.apply y)
      rw [← ih]
      congr 1
      funext i
      simp [Edit.apply,Pi.single_apply]
      split <;> ring
  map_smul' a x := by
    induction l generalizing x with
    | nil => rfl
    | cons e l ih =>
      change run l (e.apply (a • x)) = a • run l (e.apply x)
      change ∀ x, run l (a • x) = a • run l x at ih
      rw [← ih]
      congr 1
      funext i
      simp [Edit.apply,Pi.single_apply]
      split <;> ring

def divideLinear (d : Vec n) : Vec n →ₗ[ℝ] Vec n where
  toFun := divide d
  map_add' x y := by funext i; simp [divide,add_div]
  map_smul' a x := by funext i; simp [divide,mul_div_assoc]

def action (l : List (Edit n)) (d : Vec n) : Vec n →ₗ[ℝ] Vec n :=
  (runLinear (transposed l)).comp ((divideLinear d).comp (runLinear l))

theorem action_congr {l l' : List (Edit n)} {d d' : Vec n}
    (same : run l = run l') (pivots : d = d') : action l d = action l' d' := by
  apply LinearMap.ext
  intro x
  change run (transposed l) (divide d (run l x)) =
    run (transposed l') (divide d' (run l' x))
  rw [transpose_action same, same, pivots]

theorem action_correct (F : Factor n) (x : Vec n) : action F.ops F.pivot x = correct F x := rfl

def cells (l : List (Edit n)) (d : Vec n) : Cells :=
  COO.triplesEnc.encode (entries l).triples ++ vectorEnc.encode (List.ofFn d)

theorem cells_length (l : List (Edit n)) (d : Vec n) :
    (cells l d).length = 3*l.length+n+4 := by
  rw [cells,List.length_append,COO.triples_length,vector_length]
  unfold COO.height COO.weights COO.columns
  omega

def applyStored : Block := .seq sparseSetup applyInPlace

theorem stored_spec (l : List (Edit n)) (d x : Vec n)
    (h : Args s n n p u u) (space : p+(cells l d).length ≤ u) (room : u+n < 2^w)
    (mat : OutputsSlice s.mem p (cells l d)) (vec : Holds s u x) :
    ∃ t, ExecWithin w applyStored s t (34*l.length+13*n+26) ∧
      Writes w applyStored s u n ∧ Holds t u (action l d x) ∧
      Preserves s t ∧ Outside s t u n := by
  rw [cells_length] at space
  obtain ⟨triples,diag⟩ := MatrixAlgorithms.split (l := COO.triplesEnc.encode (entries l).triples)
    (r := vectorEnc.encode (List.ofFn d)) mat
  obtain ⟨len,arrays⟩ := COO.unpack_arrays triples
  rw [COO.triples_length,vector_slice] at diag
  have before : p+COO.height l.length < u := by unfold COO.height COO.weights COO.columns; omega
  obtain ⟨a,setup,ptr,_,dim,mem⟩ := sparseSetup_spec h len before (by omega) room
  have arr : COO.Arrays a (p+1) (p+COO.columns l.length) (p+COO.weights l.length) (entries l) :=
    arrays.keep (p := u) (len := n) (fun i _ => congrFun mem i) (by omega)
      (by unfold COO.columns; omega) (by unfold COO.weights COO.columns; omega)
  have eq : p+COO.weights l.length+l.length+1 = p+COO.height l.length+1 := by
    unfold COO.height
    omega
  obtain ⟨t,exec,writes,out,rest⟩ := inPlace_spec l ptr dim arr (d := d) (x := x)
    (by rw [eq]; exact fun i => (congrFun mem _).trans (diag.2 i))
    (fun i => (congrFun mem _).trans (vec i)) (by omega) (by unfold COO.columns; omega)
    (by unfold COO.weights COO.columns; omega) room
  have run := setup.within.seq exec
  exact ⟨_,run.mono (by omega),AtOps.seq setup.within (WritesIn.read rfl) writes,out,
    preserves run (show saves applyStored from by decide),fun i hi => (rest i hi).trans (congrFun mem i)⟩

def query : Block := .seq (copy 5) (.seq (.op (.copy 5 4)) applyStored)

theorem query_spec (l : List (Edit n)) (d : Vec n) :
    Implements query (cells l d) (action l d) (fun _ => 34*l.length+20*n+30) := by
  intro w p q u s x h sp mat vec
  obtain ⟨ha,hx,room⟩ := sp
  obtain ⟨a,cp,writes,buf,k,f⟩ := copy_spec (z := fun i => .inr (x i))
    h.toBounds h.dest h.source (by decide) (by omega : n < 2^w)
    room.le (by omega) (.inl hx) vec (fun _ => rfl)
  have set := exec_copy (dst := 5) ((k 4 (by decide)).trans h.dest) (by omega : u < 2^w)
  let b := a.set 5 (.inl u)
  have args : Args b n n p u u := ⟨⟨(k 1 (by decide)).trans h.one,(k 2 (by decide)).trans h.len⟩,
    (k 0 (by decide)).trans h.zero,(k 14 (by decide)).trans h.rows,(k 7 (by decide)).trans h.matrix,
    rfl,(k 4 (by decide)).trans h.dest⟩
  obtain ⟨t,exec,confined,out,_,rest⟩ := stored_spec l d x args ha.le room
    (keepSlice mat (fun i hi => f _ (by omega))) buf
  have run := cp.within.seq (set.within.seq exec)
  exact ⟨_,run.mono (by dsimp; omega),AtOps.seq cp.within writes
    (AtOps.seq set.within (WritesIn.read rfl) confined),out,
    preserves run (show saves query from by decide),fun i hi => (rest i hi).trans (f i hi)⟩

private theorem entries_inj {l k : List (Edit n)} (h : (entries l).triples = (entries k).triples) :
    l = k := by
  obtain ⟨a,b,c⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
  have len : l.length = k.length := by simpa [entries] using congrArg List.length c
  apply List.ext_getElem len
  intro i hi hj
  have hd := congrArg (fun t : List ℕ => t[i]?) a
  have hs := congrArg (fun t : List ℕ => t[i]?) b
  have hw := congrArg (fun t : List ℝ => t[i]?) c
  simp [indices,entries,hi,hj] at hd hs hw
  have de := Fin.ext hd
  have se := Fin.ext hs
  generalize l[i] = e at de se hw ⊢
  generalize k[i] = f at de se hw ⊢
  cases e; cases f
  congr

/-- The raw data admits singular diagonals. Accuracy theorems separately
require a positive factor and the stated energy comparison. -/
structure Raw (m n : ℕ) where
  square : m = n
  ops : List (Edit m)
  pivot : Vec m

def Factor.raw (F : Factor n) : Raw n n := ⟨rfl,F.ops,F.pivot⟩

def family : Family Raw where
  cells a := cells a.ops a.pivot
  inj := by
    rintro m n ⟨rfl,l,d⟩ ⟨_,k,e⟩ eq
    have both := (encProd COO.triplesEnc vectorEnc).injective
      (a₁ := ((entries l).triples,List.ofFn d)) (a₂ := ((entries k).triples,List.ofFn e)) eq
    obtain ⟨h,g⟩ := Prod.mk.inj both
    rw [entries_inj h,List.ofFn_injective g]
  action a := a.square ▸ action a.ops a.pivot
  cost {m _} a _ := 34*a.ops.length+20*m+30
  code := query
  correct := by
    rintro m n ⟨rfl,l,d⟩
    exact query_spec l d

end
end MatrixAlgorithms.SparseFactor
