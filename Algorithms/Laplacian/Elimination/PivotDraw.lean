import Algorithms.Laplacian.Elimination.Theory.PivotPool
import Algorithms.Matrix.Core.Bisection

/-! In-place sampling without replacement. Register 2 is the current pool size,
4 points at the labels, and 13 holds the real ticket. The selected label returns
in 8. The last live label replaces it before the pool shrinks. -/
namespace GraphAlgorithms.Elim.Pool.Machine
open MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open Finset MeasureTheory
noncomputable section
variable {m n w p : ℕ} {V : Finset (Fin n)} {v : Fin (m+1) → Fin n} {s d : D} {u : ℝ}

def rank : Block :=
  .seq (.op (.alu .toField 12 ![2])) <|
  .seq (.op (.alu .mul 13 ![13,12])) (Bisection.search true)

theorem rank_spec (one : s.regs 1 = .inl 1) (len : s.regs 2 = .inl (m+1))
    (ticket : s.regs 13 = .inr u) (hu : u ∈ Set.Ico 0 1) (fit : 2*(m+1) < 2^w) :
    ∃ d, ExecWithin w rank s d (10*Nat.clog 2 (m+1)+7) ∧
      d.regs 8 = .inl (slot (m := m) u hu).val ∧ Frame {j | 8 ≤ j ∧ j ≤ 14} ∅ s d := by
  let a := s.set 12 (.inr ((m+1 : ℕ) : ℝ))
  let b := a.set 13 (.inr (u * ((m+1 : ℕ) : ℝ)))
  have mul := exec_mul (s := a) (a := 13) (b := 12) (dst := 13)
    (x := u) (y := ((m+1 : ℕ) : ℝ)) ticket rfl (w := w)
  let g (j : ℕ) := ((j+1 : ℕ) : ℝ)
  have keys : Bisection.Keys true w (m+1) g b := fun _ _ => rfl
  have cut (j : ℕ) (_ : j < m+1) :
      u * ((m+1 : ℕ) : ℝ) < g j ↔ (slot (m := m) u hu).val ≤ j :=
    (Nat.floor_lt' (Nat.succ_ne_zero j)).symm.trans Nat.lt_succ_iff
  obtain ⟨d,loop,out,_⟩ := Bisection.locate keys one len rfl fit cut
  have run : ExecWithin w rank s d (10*Nat.clog 2 (m+1)+7) := by
    rw [show 10*Nat.clog 2 (m+1)+7 = 1+(1+(10*Nat.clog 2 (m+1)+5)) by omega]
    exact (exec_toField len (by omega)).within.seq (mul.within.seq loop)
  exact ⟨_,run,out,Frame.scratch run _ (by decide)⟩

structure Stored (V : Finset (Fin n)) (v : Fin m → Fin n) (p : ℕ) (s : D) : Prop where
  one : s.regs 1 = .inl 1
  size : s.regs 2 = .inl m
  base : s.regs 4 = .inl p
  labels : ∀ i : Fin m, s.mem (p+i.val) = .inl (v i).val
  inj : Function.Injective v
  mem : ∀ k, k ∈ V ↔ ∃ i, v i = k

def pop : Block :=
  .seq (.op (.alu .wordSub 2 ![2,1])) <|
  .seq (loadAt 10 10 4 2) <|
  .seq (.op (.alu .wordAdd 9 ![4,8])) <|
  .seq (.op (.load 8 9)) (.op (.store 9 10))

def program : Block := .seq rank pop

def fee (q : ℕ) := 10*Nat.clog 2 q+13

theorem pop_spec (h : Stored V v p d) (i : Fin (m+1)) (out : d.regs 8 = .inl i.val)
    (fit : m+1 < 2^w) (room : p+m < 2^w) (wide : n ≤ 2^w) :
    ∃ t, Exec w pop d t 6 ∧ t.regs 8 = .inl (v i).val ∧
      Stored (V.erase (v i)) (v ∘ remove i) p t ∧
      Frame (M := real) {j | j = 2 ∨ 8 ≤ j ∧ j ≤ 14} {p+i.val} d t := by
  let last := Fin.last m
  have size := h.size
  have one := h.one
  have base := h.base
  have labels := h.labels
  have safe : p+i.val < 2^w := by omega
  have popRun : ∃ t, Exec w pop d t 6 ∧ t.regs 8 = .inl (v i).val ∧
      t.regs 2 = .inl m ∧ t.mem = Function.update d.mem (p+i.val) (.inl (v last).val) ∧
      ∀ j : Reg, j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 10 → t.regs j = d.regs j := by
    refine ⟨_,thenDo 5 (exec_wordSub size one (by omega) (by omega)) <|
      thenDo 3 (exec_loadWordAt (a := p) (i := m) (j := (v last).val) (by exact base) rfl
        room ((v last).isLt.trans_le wide) (labels last)) <|
      thenDo 2 (exec_wordAdd (u := p) (v := i.val) (by exact base) (by exact out) safe) <|
      thenDo 1 (exec_read (a := p+i.val) rfl (labels i) safe (decide_eq_true ((v i).isLt.trans_le wide)))
        (Exec.store (M := real) (a := p+i.val)
          (by change address (K := ℝ) w (.inl (p+i.val)) = _; simp [address,safe])
          (by exact decide_eq_true ((v last).isLt.trans_le wide))),
      rfl,rfl,rfl,?_⟩
    intro j h₂ h₈ h₉ h₁₀
    simp [Data.set,Data.write,h₂,h₈,h₉,h₁₀]
  obtain ⟨t,exec,label,count,mem,keep⟩ := popRun
  have same (j : Reg) (hj : j ∉ {j : Reg | j = 2 ∨ 8 ≤ j ∧ j ≤ 14}) :
      t.regs j = d.regs j := by
    exact keep j (by rintro rfl; exact hj (by decide)) (by rintro rfl; exact hj (by decide))
      (by rintro rfl; exact hj (by decide)) (by rintro rfl; exact hj (by decide))
  refine ⟨t,exec,label,⟨(same 1 (by decide)).trans h.one,count,
    (same 4 (by decide)).trans h.base,?_,h.inj.comp (remove_inj i),Pool.erase i h.inj h.mem⟩,
    same,?_⟩
  · intro j
    rw [mem,Function.comp_apply,remove]
    split
    · rename_i eq
      change j.castSucc = i at eq
      rw [← eq,Fin.val_castSucc,Function.update_self]
    · rename_i ne
      have diff : p+j.val ≠ p+i.val := fun e => ne (Fin.ext (Nat.add_left_cancel e))
      rw [Function.update_of_ne diff]
      exact labels j.castSucc
  · intro a ha
    rw [mem,Function.update_of_ne ha]

theorem measured (h : Stored V v p s) (ticket : s.regs 13 = .inr u)
    (hu : u ∈ Set.Ico 0 1) (fit : 2*(m+1) < 2^w) (room : p+m < 2^w) (wide : n ≤ 2^w) :
    let i := slot (m := m) u hu
    ∃ t, ExecWithin w program s t (fee (m+1)) ∧ t.regs 8 = .inl (v i).val ∧
      Stored (V.erase (v i)) (v ∘ remove i) p t ∧
      Frame (M := real) {j | j = 2 ∨ 8 ≤ j ∧ j ≤ 14} {p+i.val} s t := by
  let i := slot (m := m) u hu
  obtain ⟨d,run,out,f⟩ := rank_spec h.one h.size ticket hu fit
  have size := (f.reg 2 (by decide)).trans h.size
  have one := (f.reg 1 (by decide)).trans h.one
  have base := (f.reg 4 (by decide)).trans h.base
  have labels (j) := (congrFun f.mem_eq _).trans (h.labels j)
  obtain ⟨t,exec,label,pool,keep⟩ := pop_spec
    (v := v) (p := p) ⟨one,size,base,labels,h.inj,h.mem⟩ i out (by omega) room wide
  refine ⟨t,run.seq exec.within,label,pool,fun j hj => (keep.reg j hj).trans (f.reg j ?_),
    fun a ha => (keep.mem _ ha).trans (congrFun f.mem_eq _)⟩
  exact fun he => hj (Or.inr he)

def event (w : ℕ) (init : ℝ → D) (k : Fin n) : Set ℝ :=
  {u | u ∈ Set.Ico 0 1 ∧ ∃ t c, Exec w program (init u) t c ∧ t.regs 8 = .inl k.val}

/-- The law concerns actual executions, including arbitrary initial scratch contents. -/
theorem law (init : ℝ → D) (ok : ∀ u, u ∈ Set.Ico (0:ℝ) 1 →
    Stored V v p (init u) ∧ (init u).regs 13 = .inr u)
    (fit : 2*(m+1) < 2^w) (room : p+m < 2^w) (wide : n ≤ 2^w)
    (k : Fin n) (hk : k ∈ V) :
    (volume (event w init k)).toReal = 1 / (V.card:ℝ) := by
  have base := (ok 0 ⟨le_rfl,zero_lt_one⟩).1
  obtain ⟨i,rfl⟩ := (base.mem k).mp hk
  have count : V.card = m+1 := by
    have eq : V = univ.image v := by ext x; simp [base.mem]
    rw [eq,card_image_of_injective _ base.inj,card_univ,Fintype.card_fin]
  rw [count]
  convert uniform i using 3
  ext u
  simp only [event,Set.mem_ofPred]
  refine and_congr_right fun hu => ?_
  obtain ⟨t,⟨c,_,run⟩,val,_⟩ := measured (ok u hu).1 (ok u hu).2 hu fit room wide
  constructor
  · rintro ⟨d,b,exec,out⟩
    rw [← (run.unique exec).1,val,Sum.inl.injEq,Fin.val_inj,base.inj.eq_iff] at out
    exact congrArg Fin.val out
  intro eq
  exact ⟨_,_,run,val.trans (congrArg (fun j => Sum.inl (v j).val) (Fin.ext eq))⟩

end
end GraphAlgorithms.Elim.Pool.Machine
