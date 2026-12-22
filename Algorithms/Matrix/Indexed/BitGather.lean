import Algorithms.Matrix.Indexed.Stable
import Algorithms.Machine.Algebraic.Literal

/-! Gather bits at a list of keys and decode them to two field constants.
The bit table need only be valid at the listed keys. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.BitGather
open RAMLib RAMLib.Algebraic Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} {w n a p q : ℕ} {s : D} (e : V ≃ Fin n)
    (bits : V → Bool) (xs : List V) (f : Bool → ℚ)

def decode : Block :=
  .branch (belowLength 0 12) (.op (.const 12 (.rational (f true))))
    (.op (.const 12 (.rational (f false))))

theorem decode_spec {b : Bool} (zero : s.regs 0 = .inl 0)
    (bit : s.regs 12 = .inl b.toNat) (wide : 1 < 2^w) :
    ExecWithin w (decode f) s (s.set 12 (.inr (f b : ℝ))) 3 := by
  have test := wordLt_eval (Nat.two_pow_pos w)
    ((Bool.toNat_le b).trans_lt wide) zero bit
  cases b
  · exact ⟨3,le_rfl,.branch_neg (test.trans (by simp)) (exec_rational w _)⟩
  exact ⟨2,by decide,.branch_pos (test.trans (by simp)) (exec_rational w _)⟩

def step : Block :=
  .seq (Record.read 9 1 [10]) <| .seq (loadAt 12 13 20 10) <|
  .seq (decode f) (Record.emit 6 1 [12])

def gather : Block := .loop (belowLength 9 22) (step f)

structure Table (a : ℕ) (s : D) : Prop where
  zero : s.regs 0 = .inl 0
  one : s.regs 1 = .inl 1
  base : s.regs 20 = .inl a
  data : ∀ x ∈ xs, s.mem (a+(e x).val) = .inl (bits x).toNat

def cell (x : V) : Cells := [.inr (f (bits x) : ℝ)]

theorem gather_spec (table : Table e bits xs a s)
    (cur : s.regs 9 = .inl p) (stop : s.regs 22 = .inl (p+xs.length)) (dst : s.regs 6 = .inl q)
    (gap : a+n ≤ q) (fit : p+xs.length < 2^w) (room : q+xs.length < 2^w)
    (wide : 1 < 2^w) (sep : p+xs.length ≤ q ∨ q+xs.length ≤ p)
    (data : OutputsSlice s.mem p (Stable.keys e xs)) :
    ∃ t, ExecWithin w (gather f) s t (xs.length*11+2) ∧
      OutputsSlice t.mem q (xs.map (fun x => .inr (f (bits x) : ℝ))) ∧
      ∀ j, j < q ∨ q+xs.length ≤ j → t.mem j = s.mem j := by
  have len : (xs.flatMap (cell bits f)).length = xs.length := by
    rw [Record.cells_length (n := 1) _ (fun _ => rfl),Nat.mul_one]
  obtain ⟨t,go,_,_,_,_,out,rest⟩ := Record.transformCost_spec
    (src := 9) (last := 22) (dst := 6) (body := step f) (xs := xs) (p := p) (q := q)
    (fun _ => 9) (Stable.cell e) (cell bits f) (fun _ => Nat.zero_lt_succ _) (Table e bits xs a) (by
      rintro x hx i j d tbl here fin dest low bound space _ packed
      obtain ⟨u,read,next,vals,k,mem⟩ := Record.read_spec (ptr := 9) (one := 1) [10]
        here tbl.one (by decide) (by decide) (by decide) (by decide) (bound.trans_lt fit)
        (vs := Stable.cell e x) rfl ⟨(outputsSlice_cons.mp packed).1,trivial⟩
        (by simp [Record.Valid,Stable.cell,admissible]; omega)
      simp only [List.map_cons,List.map_nil,Stable.cell,List.cons.injEq] at vals
      have load := exec_loadWordAt (s := u) (base := 20) (index := 10) (dst := 12) (tmp := 13)
        ((k _ (by decide) (by decide)).trans tbl.base) vals.1
        (by omega : a+(e x).val < 2^w) ((Bool.toNat_le _).trans_lt wide)
        ((congrFun mem _).trans (tbl.data x hx))
      let z := (u.set 13 (.inl (a+(e x).val))).set 12 (.inl (bits x).toNat)
      have sign := decode_spec (s := z) (b := bits x) f
        ((k 0 (by decide) (by decide)).trans tbl.zero) rfl wide
      let v := z.set 12 (.inr (f (bits x) : ℝ))
      obtain ⟨t,write,ptr,arr,_,fr⟩ := Record.emit_spec (s := v) (w := w) (ptr := 6) (one := 1)
        [12] ((k 6 (by decide) (by decide)).trans dest) ((k 1 (by decide) (by decide)).trans tbl.one)
        (by decide) (by decide) space (vs := cell bits f x) rfl (by simp [cell,Record.Valid,admissible])
      have run : ExecWithin w (step f) d t 9 := read.within.seq (load.within.seq (sign.seq write.within))
      have same (r) (h : r < j ∨ j+(cell bits f x).length ≤ r) : t.mem r = d.mem r :=
        (fr r h).trans (congrFun mem r)
      refine ⟨t,run,⟨(Frame.saved run 0 (by rfl)).trans tbl.zero,
        (Frame.saved run 1 (by rfl)).trans tbl.one,(Frame.saved run 20 (by rfl)).trans tbl.base,
        fun y hy => (same _ (.inl (by omega))).trans (tbl.data y hy)⟩,
        (Frame.saved write.within 9 (by decide)).trans next,
        (Frame.saved run 22 (by rfl)).trans fin,ptr,arr.slice,same⟩)
    fit (by rw [len]; exact room) (by rw [show xs.flatMap (Stable.cell e) = Stable.keys e xs from rfl,
      Stable.keys_length]) (by rw [len]; exact sep) table cur stop dst data
  rw [len] at rest
  rw [Record.sum_fixed] at go
  unfold cell at out
  rw [← List.map_eq_flatMap] at out
  exact ⟨t,go,out,rest⟩

end MatrixAlgorithms.Indexed.BitGather
