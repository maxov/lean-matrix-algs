import Algorithms.Cut.Uniform.Complexity.Theory.ScheduleCost
import Algorithms.Machine.IntegerSearch.StrictLog
import Algorithms.Machine.IntegerSearch.WordCeil
import Algorithms.Machine.Algebraic.Literal
import Algorithms.Machine.RAM.Prefix

/-! Loop limits as words. Slot one contains the unit word throughout.
The programs take the vertex count, number of tests, and routing quality
as field values. -/
noncomputable section
namespace UniformCut.RAM.Counters
open RealCut RAMLib RAMLib.Algebraic Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {w : ℕ} {K : ℝ} {s : Data real 6} {V T : Type}

def four := Registers.initial (show 4 ≤ 6 by decide)
def five := Registers.initial (show 5 ≤ 6 by decide)

theorem fuel_spec (input : s.regs 0 = .inr K) (one : s.regs 1 = .inl 1)
    (fit : fuel K < 2^w) :
    ∃ t, ExecWithin w (strictLog four) s t (4*fuel K+6) ∧
      t.regs 3 = .inl (fuel K) ∧ Frame {2,3} ∅ s t :=
  let ex := pow_unbounded_of_one_lt K (show (1:ℝ) < 2 by norm_num)
  strictLog_spec (u := four) input one (Nat.find_spec ex) (fun _ h => Nat.find_min' ex h) fit

def labels : Code real 6 :=
  .seq (.op (.alu .add 0 ![0,0])) <|
  .seq (fieldClog 0 1 2 3) <|
  .seq (.op (.alu .toField 0 ![3])) <|
  .seq (.op (.alu .mul 2 ![5,5])) <|
  .seq (.op (.alu .mul 0 ![2,0])) (wordCeil five)

theorem labels_spec (js : List T) (input : s.regs 0 = .inr (js.length:ℝ))
    (one : s.regs 1 = .inl 1) (quality : s.regs 5 = .inr K)
    (small : Nat.clog 2 (2*js.length) < 2^w) (fit : rounds js K < 2^w) :
    ∃ t, Exec w labels s t (4*Nat.clog 2 (2*js.length)+4*rounds js K+13) ∧
      t.regs 4 = .inl (rounds js K) ∧ t.mem = s.mem := by
  let k := Nat.clog 2 (2*js.length)
  let d := s.set 0 (.inr (↑(2*js.length:ℕ):ℝ))
  have first : Exec (M := real) w (.op (.alu .add 0 ![0,0])) s d 1 := by
    unfold d
    rw [Nat.cast_mul,Nat.cast_ofNat,two_mul]
    exact exec_add input input
  have count : Nat.clog 2 ⌈(↑(2*js.length:ℕ):ℝ)⌉₊ < 2^w := by simpa only [Nat.ceil_natCast] using small
  obtain ⟨a,h,idx,_,f⟩ := fieldClog_spec (s := d) (arg := 0) (one := 1) (value := 2)
    (count := 3) (x := (↑(2*js.length:ℕ):ℝ)) rfl one count (by decide) (by decide) (by decide)
  rw [Nat.ceil_natCast] at h idx
  have q : a.regs 5 = .inr K := (f.reg 5 (by decide)).trans quality
  let v := ((a.set 0 (.inr (k:ℝ))).set 2 (.inr (K*K))).set 0 (.inr (K*K*k))
  have arg : v.regs 0 = .inr (K*K*k) := rfl
  have unit : v.regs 1 = .inl 1 := (f.reg 1 (by decide)).trans one
  obtain ⟨t,run,out,_,rest⟩ := wordCeil_spec (u := five) arg unit fit
  rw [show 4*Nat.clog 2 (2*js.length)+4*rounds js K+13 =
    1+((4*k+4)+(1+(1+(1+(4*rounds js K+5))))) by unfold k; omega]
  exact ⟨_,first.seq (h.seq ((exec_toField idx small).seq
    ((exec_mul (x := K) (y := K) (by exact q) (by exact q)).seq
      ((exec_mul (x := K*K) (y := (k:ℝ)) rfl rfl).seq run)))),out,rest.mem_eq.trans f.mem_eq⟩

theorem iters_eq (vs : List V) :
    iters vs = Nat.clog 2 (max (Nat.clog 2 vs.length) 2) := by
  let k := Nat.clog 2 (max (Nat.clog 2 vs.length) 2)
  have u : max (Nat.clog 2 vs.length) 2 ≤ 2^k := Nat.le_pow_clog Nat.one_lt_two _
  have h : vs.length ≤ 2^(2^k) :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp ((le_max_left ..).trans u)
  apply le_antisymm
  · refine max_le ?_ (Nat.find_min' (iter_exists vs) (by exact_mod_cast h))
    exact (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by simp)
  apply Nat.clog_le_of_le_pow
  refine max_le (Nat.clog_le_of_le_pow ?_) ?_
  · have e := Nat.find_spec (iter_exists vs)
    have m : vs.length ≤ 2^(2^Nat.find (iter_exists vs)) := by exact_mod_cast e
    exact m.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right
      (by decide) (le_max_right ..)))
  simpa using Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ iters vs from le_max_left ..)

def iterations : Code real 6 :=
  .seq (fieldClog 0 1 2 3) <| .seq (.op (.alu .toField 0 ![3])) <|
  .seq (.op (.const 2 (.rational 2))) <| .seq (takeMax 0 2) (fieldClog 0 1 2 3)

theorem iterations_spec (vs : List V) (input : s.regs 0 = .inr (vs.length:ℝ))
    (one : s.regs 1 = .inl 1) (small : Nat.clog 2 vs.length < 2^w)
    (fit : iters vs < 2^w) :
    ∃ t, Exec w iterations s t (4*Nat.clog 2 vs.length+4*iters vs+12) ∧
      t.regs 3 = .inl (iters vs) ∧ t.mem = s.mem := by
  obtain ⟨a,h,idx,_,f⟩ := fieldClog_spec (value := 2) (count := 3) input one
    (by simpa using small : Nat.clog 2 ⌈(vs.length:ℝ)⌉₊ < 2^w) (by decide) (by decide) (by decide)
  rw [Nat.ceil_natCast] at h idx
  let k := Nat.clog 2 vs.length
  let u := (a.set 0 (.inr (k:ℝ))).set 2 (.inr ((2:ℚ):ℝ))
  obtain ⟨d,pick,b,frame⟩ := takeMax_spec (K := ℝ) (s := u) (a := 0) (b := 2)
    (x := (k:ℝ)) (y := ((2:ℚ):ℝ)) w rfl rfl
  have eq : Nat.clog 2 ⌈max (k:ℝ) ((2:ℚ):ℝ)⌉₊ = iters vs := by
    rw [iters_eq]
    rw [show max (k:ℝ) ((2:ℚ):ℝ) = (↑(max k 2:ℕ):ℝ) by simp,Nat.ceil_natCast]
  have unit : d.regs 1 = .inl 1 := (frame.reg _ (by decide)).trans ((f.reg 1 (by decide)).trans one)
  obtain ⟨t,e,r,_,rest⟩ := fieldClog_spec (value := 2) (count := 3) b unit
    (by rw [eq]; exact fit) (by decide) (by decide) (by decide)
  rw [eq] at e r
  rw [show 4*Nat.clog 2 vs.length+4*iters vs+12 =
    4*k+4+(1+(1+(2+(4*iters vs+4)))) by unfold k; omega]
  exact ⟨_,h.seq ((exec_toField idx small).seq ((exec_rational w 2).seq (pick.seq e))),r,
    rest.mem_eq.trans (frame.mem_eq.trans f.mem_eq)⟩

end UniformCut.RAM.Counters
