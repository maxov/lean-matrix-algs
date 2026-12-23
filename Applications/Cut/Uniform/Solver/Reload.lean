import Applications.Cut.Uniform.Solver.Advance
import Applications.Cut.Uniform.Solver.Assembly.Start

/-! Keep the controller arrays below the occupation vector. Skip
the first reload since the request is already in place. Each later
request reads the preceding rounded vector before reusing its space. -/
noncomputable section
namespace UniformCut.RAM.RateLoop
open MatrixAlgorithms GraphAlgorithms GraphAlgorithms.Elim GraphAlgorithms.Elim.Incidence
open RAMLib RAMLib.Registers Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m k prec w v g h j u : ℕ} {x y : Data real 25}
    {G : GraphAlgorithms.Graph n m} {α d : Vec n}

def persistent (i : Fin 25) := i = 3 ∨ i = 8 ∨ i = 17 ∨ i = 18 ∨ i = 19

structure Saved (h n w : ℕ) (x y : Data real 25) : Prop where
  frame : ∀ j, j < h ∨ Assembly.next n h+2^w ≤ j → y.mem j = x.mem j
  regs : ∀ i, persistent i → y.regs i = x.regs i

theorem Saved.refl (h n w : ℕ) (x : Data real 25) : Saved h n w x x :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem Saved.update {z : Data real 25} (a : Saved h n w x y) (b : Updated y z w (h+n+n) h d) :
    Saved h n w x z := by
  have fixed : ∀ j, persistent j → ∀ i, locals i ≠ j := by unfold persistent; decide
  exact ⟨fun i hi => (b.frame i hi).trans (a.frame i hi),
    fun j hj => (b.regs j (fixed j hj)).trans (a.regs j hj)⟩

structure Base (G : GraphAlgorithms.Graph n m) (α : Vec n) (u g h : ℕ)
    (x : Data real 25) : Prop where
  resident : Assembly.Resident G α u g (view (Registers.initial (by decide : 24 ≤ 25)) x)
  edges : COO.columns m+m ≤ h
  weights : u+m ≤ h
  degree : g+n ≤ h

def args (h u g n m k prec j : ℕ) : Code real 25 :=
  if j = 0 then .skip else
    rename (Assembly.scratchRegs.trans (Registers.initial (by decide : 24 ≤ 25)))
      (Assembly.request n m u g h j prec (logCopies n k) k)

def input (G : GraphAlgorithms.Graph n m) (α : Vec n) (h k prec j : ℕ) (d : Vec n)
    (x : Data real 25) :=
  OutputsSlice x.mem (Assembly.next n h) (Assembly.job G α d j prec (logCopies n k) k).front

theorem reload (base : Base G α u g h x) (old : Saved h n w x y)
    (wide : Machine.Stream.Wide n m (logCopies n k) prec k w)
    (space : Assembly.next n h+2^w ≤ 2^v)
    (bound : Machine.Stream.frontSize n m < 2^w)
    (ready : if j = 0 then input G α h k prec j d y else
      ∀ i, y.mem (h+i.val) = .inr (d i)) :
    ∃ z, ExecWithin v (args h u g n m k prec j) y z (21*m+34*n+77) ∧
      Saved h n w x z ∧ input G α h k prec j d z := by
  by_cases first : j = 0
  · rw [args,ite_eq_left first]
    rw [ite_eq_left first] at ready
    exact ⟨y,⟨0,Nat.zero_le _,.skip⟩,old,ready⟩
  rw [ite_eq_right first] at ready
  have edges := base.edges
  have weights := base.weights
  have degree := base.degree
  let a := Assembly.scratchRegs.trans (Registers.initial (by decide : 24 ≤ 25))
  have live : Assembly.Resident G α u g (view a y) := by
    refine ⟨?_,?_,?_,?_⟩
    · exact fun i => (old.frame (1+i.val) (.inl (by unfold COO.columns at edges; omega))).trans
        (base.resident.rows i)
    · exact fun i => (old.frame (COO.columns m+i.val) (.inl (by omega))).trans (base.resident.cols i)
    · exact fun i => (old.frame (u+i.val) (.inl (by omega))).trans (base.resident.weights i)
    · exact fun i => (old.frame (g+i.val) (.inl (by omega))).trans (base.resident.degree i)
  have dim : Machine.Stream.Wide n m (logCopies n k) prec k v := by
    have le : w ≤ v := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.le_add_left ..).trans space)
    exact Nat.le_trans wide le
  obtain ⟨t,go,data,keep⟩ := Assembly.request_spec (h := d) live (p := h) ready
    edges weights degree dim ((Nat.add_lt_add_left bound _).trans_le space) j
  obtain ⟨cost,le,exec⟩ := go
  have run : ExecWithin v (rename a (Assembly.request n m u g h j prec (logCopies n k) k))
      y (merge a y t) (21*m+34*n+77) := ⟨_,le,Registers.exec a exec⟩
  rw [args,ite_eq_right first]
  refine ⟨_,run,⟨?_,?_⟩,data⟩
  · exact fun i hi => (keep i (by omega)).trans (old.frame i hi)
  · intro i hi
    exact (Frame.saved run i (by rcases hi with rfl|rfl|rfl|rfl|rfl <;> rfl)).trans (old.regs i hi)

end UniformCut.RAM.RateLoop
