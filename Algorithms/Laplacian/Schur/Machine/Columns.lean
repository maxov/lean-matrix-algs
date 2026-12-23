import Algorithms.Laplacian.Schur.Machine.Products
import Algorithms.Laplacian.Schur.Machine.Basis

/-! Build each column by applying the lifted preconditioner to one basis
vector. The three temporary products can occupy future output rows,
so the only additional scratch is the space after the final row. -/
noncomputable section
namespace GraphAlgorithms.Schur.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.SparseFactor
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
variable {n w p r z : ℕ} {s t : D} {i : Fin n} {A : Mat n}

abbrev tableBase (p n : ℕ) := childEnd p n+n/2*(n/2)
abbrev editCount (A : Mat n) := (build A (Halving.order n)).ops.length

structure Resident (p : ℕ) (A : Mat n) (s : D) : Prop extends Stored p A s where
  system : Holds s (child p n) (Dense.flat (smaller A))
  inverse : Holds s (childEnd p n) (Dense.flat (Halving.dense (smaller A)))

theorem Resident.keep (h : Resident p A s)
    (same : ∀ j, j < tableBase p n → t.mem j = s.mem j) : Resident p A t := by
  have a : child p n+n/2*(n/2) = childEnd p n := rfl
  have b : childEnd p n+n/2*(n/2) = tableBase p n := rfl
  exact ⟨h.toStored.keep (fun j hj => same j (by omega)),
    fun i => (same _ (by omega)).trans (h.system i),
    fun i => (same _ (by omega)).trans (h.inverse i)⟩

structure Pointers (n p r z : ℕ) (s : D) : Prop where
  one : s.regs 1 = .inl 1
  count : s.regs 16 = .inl z
  dim : s.regs 18 = .inl n
  system : s.regs 19 = .inl (child p n)
  inverse : s.regs 20 = .inl (childEnd p n)
  src : s.regs 21 = .inl p
  dest : s.regs 22 = .inl r
  array : s.regs 23 = .inl (rows p n)

abbrev reserved (i : Reg) := i.val < 2 ∨ 15 ≤ i.val

def Fixed (s t : D) := ∀ i, reserved i → t.regs i = s.regs i

theorem Fixed.trans {u : D} (a : Fixed s t) (b : Fixed t u) : Fixed s u :=
  fun i hi => (b i hi).trans (a i hi)

theorem Pointers.keep (h : Pointers n p r z s) (f : Fixed s t) : Pointers n p r z t := by
  obtain ⟨a,b,c,d,e,g,l,m⟩ := h
  constructor <;> rw [f] <;> first | assumption | decide

private theorem fixed_of_scratch {b : ℕ} {c : Block} (run : ExecWithin w c s t b)
    (ok : c.ops.all fun o => (Frame.destination o).all fun i => decide (¬ reserved i)) :
    Fixed s t := by
  have check := Frame.registers run {i | ¬ reserved i} ok
  exact fun i hi => check.reg i fun h => h hi

def makeColumn : Block :=
  .seq basis <| .seq (applyEdits false) <| .seq diagonalPart (applyEdits true)

def makeTime (n z : ℕ) := (2+(1+(n*9+2))) + ((9+(1+(z*16+2))) +
  (diagonalTime n + (9+(1+(z*18+2)))))

theorem makeColumn_spec (many : 2 ≤ n) (h : Pointers n p r (editCount (modelAt A many)) s)
    (idx : s.regs 17 = .inl i.val) (memory : Resident p (modelAt A many) s)
    (low : tableBase p n ≤ r) (room : tempEnd r n (n/2) < 2^w) :
    ∃ t, ExecWithin w makeColumn s t (makeTime n (editCount (modelAt A many))) ∧
      Holds t r (fun j => Halving.dense A j i) ∧ Fixed s t ∧
      (∀ j, j < r ∨ tempEnd r n (n/2) ≤ j → t.mem j = s.mem j) := by
  let B := modelAt A many
  let l := (build B (Halving.order n)).ops
  have sep : vals p n+l.length ≤ r := by
    have fit : l.length ≤ n*n := edits_fit B
    unfold tableBase childEnd child limit at low
    omega
  have fit : r+n < 2^w := by unfold tempEnd at room; omega
  obtain ⟨d,init,vec,f⟩ := basis_spec h.one h.dest h.dim idx fit
  have a := fixed_of_scratch init.within (by decide)
  have ptr := h.keep a
  have stored := memory.keep (t := d) (fun j hj => f j (by omega))
  obtain ⟨e,forward,y,g⟩ := applyEdits_spec false l ptr.one ptr.dest ptr.dim ptr.count ptr.array
    stored.data vec sep fit
  have b := fixed_of_scratch forward.within (by decide)
  have ptr' := ptr.keep b
  have saved := stored.keep (t := e) (fun j hj => g j (by omega))
  obtain ⟨u,diag,x,o⟩ := diagonalPart_spec ptr'.one ptr'.dest ptr'.dim many
    ptr'.system ptr'.inverse ptr'.src saved.system saved.inverse saved.mat y low room
  have c := fixed_of_scratch diag (by decide)
  have ptr'' := ptr'.keep c
  have old := saved.keep (t := u) (fun j hj => o j (by omega))
  obtain ⟨t,back,out,v⟩ := applyEdits_spec true l ptr''.one ptr''.dest ptr''.dim ptr''.count
    ptr''.array old.data x sep fit
  have tail := fixed_of_scratch back.within (by decide)
  refine ⟨_,init.within.seq (forward.within.seq (diag.seq back.within)),?_,
    a.trans (b.trans (c.trans tail)),?_⟩
  · rw [← Halving.column A many i]
    exact out
  intro j hj
  have far : j < r ∨ r+n ≤ j := by unfold tempEnd at hj; omega
  exact (v j far).trans ((o j hj).trans ((g j far).trans (f j far)))

abbrev tableEnd (p n : ℕ) := tableBase p n+n*n+3*(n/2)
private abbrev rowAt (p n i : ℕ) := tableBase p n+n*i

private structure Done (p : ℕ) (A : Mat n) (many : 2 ≤ n) (s : D) (i : ℕ) (t : D) : Prop where
  idx : t.regs 17 = .inl i
  ptr : Pointers n p (rowAt p n i) (editCount (modelAt A many)) t
  stored : ∀ j : Fin n, j.val < i → Holds t (rowAt p n j.val) (fun l => Halving.dense A l j)
  save : t.regs 0 = s.regs 0 ∧ t.regs 15 = s.regs 15
  frame : ∀ j, j < tableBase p n ∨ tableEnd p n ≤ j → t.mem j = s.mem j

private def makeNext : Block :=
  .seq makeColumn <| .seq (.op (.alu .wordAdd 22 ![22,18])) (.op (.alu .wordAdd 17 ![17,1]))

private theorem makeNext_spec (many : 2 ≤ n) (memory : Resident p (modelAt A many) s)
    (room : tableEnd p n < 2^w) (h : Done p A many s i t) :
    ∃ d, ExecWithin w makeNext t d (makeTime n (editCount (modelAt A many))+2) ∧
      Done p A many s (i.val+1) d := by
  have data := memory.keep (t := t) (fun j hj => h.frame _ (.inl hj))
  have large : tableBase p n ≤ rowAt p n i := Nat.le_add_right ..
  have next := Nat.mul_le_mul_left n i.isLt
  rw [Nat.mul_succ] at next
  have upper : tempEnd (rowAt p n i) n (n/2) ≤ tableEnd p n := by
    unfold tempEnd tableEnd rowAt; omega
  obtain ⟨e,run,out,kept,f⟩ := makeColumn_spec (A := A) (i := i) many h.ptr h.idx data large (upper.trans_lt room)
  have ptr := h.ptr.keep kept
  have cap : rowAt p n i+n < 2^w := by unfold tempEnd at upper; omega
  have move := exec_wordAdd (dst := 22) ptr.dest ptr.dim cap
  have inc := exec_wordAdd (x := e.set 22 (.inl (rowAt p n i+n))) (dst := 17)
    (a := 17) (b := 1) (u := i.val) (v := 1) ((kept 17 (by decide)).trans h.idx)
    ptr.one (by omega : i.val+1 < 2^w)
  refine ⟨_,run.seq (move.seq inc).within,rfl,
    ⟨ptr.one,ptr.count,ptr.dim,ptr.system,ptr.inverse,ptr.src,?_,ptr.array⟩,
    ?_,⟨(kept 0 (by decide)).trans h.save.1,(kept 15 (by decide)).trans h.save.2⟩,
    fun j hj => (f j (hj.imp (fun a => a.trans_le large) (fun b => upper.trans b))).trans (h.frame j hj)⟩
  · rw [show rowAt p n (i.val+1) = rowAt p n i+n by simp [rowAt,Nat.mul_succ,Nat.add_assoc]]
    rfl
  intro j hj
  by_cases eq : j = i
  · subst j
    exact out
  have lt : j.val < i.val := by omega
  have le := Nat.mul_le_mul_left n lt
  rw [Nat.mul_succ] at le
  exact fun l => (f (rowAt p n j+l.val) (.inl (by unfold rowAt; omega))).trans (h.stored j lt l)

def buildColumns : Block := .loop (belowLength 17 18) makeNext

theorem buildColumns_spec (many : 2 ≤ n) (memory : Resident p (modelAt A many) s)
    (h : Pointers n p (tableBase p n) (editCount (modelAt A many)) s)
    (idx : s.regs 17 = .inl 0) (room : tableEnd p n < 2^w) :
    ∃ t, ExecWithin w buildColumns s t (n*(makeTime n (editCount (modelAt A many))+2+2)+2) ∧
      Holds t (tableBase p n) (Dense.flat (Halving.dense A)ᵀ) ∧
      Pointers n p (tableBase p n+n*n) (editCount (modelAt A many)) t ∧
      t.regs 0 = s.regs 0 ∧ t.regs 15 = s.regs 15 ∧
      (∀ j, j < tableBase p n ∨ tableEnd p n ≤ j → t.mem j = s.mem j) := by
  have first : Done p A many s 0 s :=
    ⟨idx,by simpa [rowAt] using h,fun _ h => (Nat.not_lt_zero _ h).elim,
      ⟨rfl,rfl⟩,fun _ _ => rfl⟩
  have fit := (Nat.le_mul_self n).trans_lt (show n*n < 2^w from by unfold tableEnd at room; omega)
  obtain ⟨t,run,done⟩ := scan (body := makeNext)
    (b := makeTime n (editCount (modelAt A many))+2) 17 18 fit (Done p A many s)
    (fun _ _ g => ⟨g.idx,g.ptr.dim⟩) first
    (fun j _ g hj => makeNext_spec (i := ⟨j,hj⟩) many memory room g)
  refine ⟨_,run,?_,done.ptr,done.save.1,done.save.2,done.frame⟩
  intro j
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [Dense.flat_apply]
  change t.mem (tableBase p n+(b.val+n*a.val)) = _
  rw [Nat.add_comm b.val,← Nat.add_assoc]
  exact done.stored a a.isLt b

end GraphAlgorithms.Schur.Machine
