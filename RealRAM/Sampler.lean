import RealRAM.SamplePaths
import Mathlib.Data.Nat.Prime.Basic

namespace RealRAM.Random
noncomputable section
variable {α : Type}

theorem Tree.Reaches.tape {t : Tree α} {a : α} {i : ℕ} (h : t.Reaches a i) :
    ∃ ω, t.walk ω 0 = (a,i) := by
  induction h with
  | here x => exact ⟨fun _ => false,rfl⟩
  | @left l r x i h ih =>
    obtain ⟨ω,hw⟩ := ih
    let ν : Tape := fun j => Nat.casesOn j false ω
    have e : l.walk ν 1 = (x,i) := by rw [Tree.shift]; simpa [ν,add_comm 1] using hw
    exact ⟨ν,by change ((l.walk ν 1).1,(l.walk ν 1).2+1) = _; rw [e]⟩
  | @right l r x i h ih =>
    obtain ⟨ω,hw⟩ := ih
    let ν : Tape := fun j => Nat.casesOn j true ω
    have e : r.walk ν 1 = (x,i) := by rw [Tree.shift]; simpa [ν,add_comm 1] using hw
    exact ⟨ν,by change ((r.walk ν 1).1,(r.walk ν 1).2+1) = _; rw [e]⟩

open Classical in
theorem Tree.dyadic (t : Tree α) (n : ℕ) (h : t.depth ≤ n) (p : α → ℕ → Prop) :
    ∃ m : ℕ, t.prob p * 2^n = (m : ℝ) := by
  induction t generalizing n p with
  | leaf x =>
    by_cases hp : p x 0
    · exact ⟨2^n,by simp [prob,expect,hp]⟩
    exact ⟨0,by simp [prob,expect,hp]⟩
  | fork l r hl hr =>
    cases n with
    | zero => simp [depth] at h
    | succ n =>
      simp only [depth,Nat.succ_le_succ_iff,max_le_iff] at h
      obtain ⟨a,ha⟩ := hl n h.1 (fun x i => p x (i+1))
      obtain ⟨b,hb⟩ := hr n h.2 (fun x i => p x (i+1))
      refine ⟨a+b,?_⟩
      rw [Nat.cast_add,← ha,← hb,pow_succ]
      simp only [prob,expect]
      ring

theorem Tree.no_third (t : Tree α) (p : α → ℕ → Prop) : t.prob p ≠ 1/3 := by
  intro h
  obtain ⟨m,hm⟩ := t.dyadic t.depth le_rfl p
  rw [h] at hm
  have e : (2:ℝ)^t.depth = 3*m := by linarith
  have d : 3 ∣ 2^t.depth := ⟨m,by exact_mod_cast e⟩
  exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow d)

namespace Sample

structure Input where
  n : ℕ
  k : ℕ
  pos : 0 < n

def inputs : Layout Input where
  holds a s := s.nat 0 0 = a.n ∧ s.nat 0 1 = a.k
  total a := ⟨⟨fun _ i => if i = 0 then a.n else a.k,0⟩,rfl,rfl⟩
  unique := by
    rintro ⟨n,k,h⟩ ⟨m,j,g⟩ s ⟨hn,hk⟩ ⟨hm,hj⟩
    exact Input.mk.injEq .. |>.mpr ⟨hn.symm.trans hm,hk.symm.trans hj⟩

def outputs : Layout (Option ℕ) where
  holds y s := decode s = y
  total := by
    rintro (_|y)
    · exact ⟨⟨0,0⟩,rfl⟩
    exact ⟨⟨fun b _ => if b = 5 then 1 else y,0⟩,rfl⟩
  unique _ _ _ h g := h.symm.trans g

theorem reached (a : Input) (s : Memory) (h : inputs.holds a s)
    (r : Outcome) (i : ℕ) (hr : (sampler.law s).Reaches r i) :
    (∀ y, decode r.value = some y → y < a.n) ∧ r.usage.steps ≤ cap a.n a.k := by
  obtain ⟨ω,hw⟩ := hr.tape
  have g := paths a.pos h.1 h.2 ω 0
  simp only [RandomCode.execute,hw] at g
  exact ⟨g.2.1,g.2.2.2.1⟩

open Classical in
def algorithm : RandomizedAlgorithm inputs outputs (fun z y => y < z.n) false where
  code := sampler
  writes := writes
  time z := cap z.n z.k
  peak z := max z.k (2*z.n+5)
  bits z := z.k * width z.n
  success z := 1 - reject z.n ^ z.k
  expectedTime z := 73 + 58 * (width z.n : ℝ)
  expectedBits z := 2 * (width z.n : ℝ)
  tail z t := if t < cap z.n z.k then 1 else 0
  paths := by
    intro z s h ω i
    obtain ⟨fr,_,bits,tm,pk⟩ := paths z.pos h.1 h.2 ω i
    exact ⟨fr,⟨_,rfl⟩,tm,bits,pk⟩
  correct := by
    intro z s h
    rw [← failure z.pos h.1 h.2]
    unfold mass Tree.prob
    rw [sub_eq_add_neg,← neg_one_mul]
    conv_lhs => lhs; rw [← (sampler.law s).const 1]
    rw [← Tree.linear]
    apply Tree.mono_on
    intro r i hr
    cases e : decode r.value with
    | none => simp [outputs,e]
    | some y =>
      have ok : ∃ v, v < z.n ∧ outputs.holds (some v) r.value :=
        ⟨y,(reached z s h r i hr).1 _ e,e⟩
      simp only [ite_eq_left ok,reduceCtorEq,ite_false]
      norm_num
  meanTime z _ h := expectedTime z.pos h.1 h.2
  meanBits z _ h := expectedBits z.pos h.1 h.2
  slow := by
    intro z s h t
    rw [← (sampler.law s).const (if t < cap z.n z.k then 1 else 0)]
    apply Tree.mono_on
    intro r i hr
    have := (reached z s h r i hr).2
    split_ifs <;> first | omega | norm_num

end Sample
end
end RealRAM.Random
