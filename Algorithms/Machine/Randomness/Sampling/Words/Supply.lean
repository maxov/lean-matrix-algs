module

public import Algorithms.Machine.Randomness.Sampling.Words.Draw
import CslibFrontier.Computability.WordRAM.Randomized.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame

/-! A packed source at an arbitrary base address. The bit implementation
uses only the constant bound one for randomness and never stores an
unpacked bit tape. -/
@[expose] public section
namespace RAMLib.Words
open Cslib Cslib.Probability Cslib.WordRAM
open scoped Randomized
noncomputable section
abbrev Buffer (n b : ℕ) := Fin n → Fin (2^b)

abbrev ptr : Fin 11 := 2
abbrev cnt : Fin 11 := 9
abbrev addr : Fin 11 := 10

def save : Block := ram[addr ← ptr + cnt; *addr ← acc; cnt ← cnt + one]
def generate (s : Source) : Block := .loop (.lt cnt 3) (.seq (draw s) save)

def words (p n b : ℕ) (x : State) : Buffer n b :=
  fun i => Fin.ofNat (2^b) (x.mem (p+i.val))

def Written (p n b : ℕ) (x y : State) :=
  y.regs 0 = 0 ∧ (∀ i : Fin n, y.mem (p+i.val) < 2^b) ∧
    ∀ a, a < p ∨ p+n ≤ a → y.mem a = x.mem a

variable {p n b w : ℕ} {x : State} (s : Source)

theorem written_at {y : State} (h : Written p n b x y) (i : Fin n) :
    y.mem (p+i.val) = (words p n b y i).val := (Nat.mod_eq_of_lt (h.2.1 i)).symm

def mask (p n b : ℕ) (x : State) (t : Buffer n b) : Buffer n b :=
  fun i => if i.val < x.regs cnt then words p n b x i else t i

private theorem generate_law (fit : Fits w (p+n)) (wide : Fits w (2^b)) :
    ∀ (d : ℕ) (x : State), Config b x → x.regs ptr = p → x.regs 3 = n →
    x.regs cnt + d = n → (∀ i < x.regs cnt, x.mem (p+i) < 2^b) →
    ExecRandLaw w (generate s) x (Written p n b x) ((per s b+5)*d+2) (calls s b*d)
      (words p n b) ((PMF.uniformOfFintype (Buffer n b)).map (mask p n b x))
  | 0,x,h,_,size,e,prior => by
    have same : mask p n b x = Function.const _ (words p n b x) := by
      funext u i
      exact ite_eq_left (by omega)
    rw [same,PMF.map_const,Nat.mul_zero,Nat.mul_zero]
    exact ExecRandLaw.loop_exit (by simp [Cond.Holds,size]; omega)
      ⟨h.zero,fun i => prior _ (by omega),fun _ _ => rfl⟩
  | d+1,x,h,base,size,e,prior => by
    let j := x.regs cnt
    have hj : j < n := by unfold j; omega
    let next (y : State) := ((y.set addr (p+j)).write (p+j) (y.regs 6)).set cnt (j+1)
    have store (y : State) (r : Ready b x y) : ExecWithin w save y (next y) 3 := by
      obtain ⟨c,v,a,_,k,_⟩ := r
      have aa : y.regs ptr = p := a.trans base
      have kk : y.regs cnt = j := k
      have ho := c.one
      unfold Fits at fit wide
      unfold save
      wram_exec * [aa,kk,ho,one,ptr,cnt,acc,addr]
    let inv (z : State) := ∃ y, Ready b x y ∧ z = next y
    have body := (draw_law s h wide).seq_det_right (Q := inv)
      (fun y r => ⟨next y,store y r,⟨y,r,rfl⟩,rfl⟩)
    let tail (u : ℕ) (t : Buffer n b) : Buffer n b :=
      mask p n b x (Function.update t ⟨j,hj⟩ (Fin.ofNat _ u))
    have run := ExecRandLaw.loop_iter (Q := Written p n b x) (cond := .lt cnt 3)
      (κ := fun u => (PMF.uniformOfFintype (Buffer n b)).map (tail u))
      (by simp [Cond.Holds,size]; omega) body (fun z ⟨y,r,hy⟩ => by
        subst z
        have mem : (next y).mem = Function.update x.mem (p+j) (y.regs 6) := by
          change Function.update y.mem _ _ = _
          rw [r.2.2.2.2.2]
        have newer : (next y).regs cnt = j+1 := rfl
        have old (i : ℕ) (lt : i < j) : (next y).mem (p+i) = x.mem (p+i) := by
          rw [mem,Function.update_of_ne (by omega)]
        have done := generate_law fit wide d (next y)
          ⟨r.1.zero,r.1.one,r.1.width,r.1.cap⟩ (r.2.2.1.trans base)
          (r.2.2.2.1.trans size) (by rw [newer]; unfold j; omega)
          (by
            intro i hi
            rw [newer] at hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
            · rw [old i hi]; exact prior _ hi
            rw [mem,Function.update_self]
            exact r.2.1)
        have obs : mask p n b (next y) = tail (y.regs 6) := by
          funext t i
          unfold mask tail
          simp only [mask,newer,show x.regs cnt = j from rfl]
          by_cases eq : i = ⟨j,hj⟩
          · subst i
            simp [words,mem]
          rw [Function.update_of_ne eq]
          have ne : i.val ≠ j := fun e => eq (Fin.ext e)
          simp [ne,words,mem,le_iff_lt_or_eq (a := i.val) (b := j)]
        rw [obs] at done
        exact done.mono (by
          rintro t ⟨zero,written,frame⟩
          exact ⟨zero,written,fun i hi => (frame i hi).trans
            (by rw [mem,Function.update_of_ne (by omega)])⟩) le_rfl le_rfl)
    refine (run.congr_law ?_).mono (fun _ h => h) (by rw [Nat.mul_succ]; omega)
      (by rw [Nat.mul_succ]; omega)
    rw [PMF.bind_map]
    conv_rhs => rw [← PMF.uniformOfFintype_update (i := ⟨j,hj⟩), PMF.map_bind]
    congr 1
    funext u
    rw [PMF.map_comp]
    have ueq : Fin.ofNat (2^b) u.val = u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
    simp only [Function.comp_apply,tail,ueq,Function.comp_def]


def start (p n b : ℕ) : State :=
  (((((⟨fun _ => 0,fun _ => 0⟩ : State).set 1 1).set 2 p).set 3 n).set 4 b).set 5 (2^b-1)

def time (n b : ℕ) := (per s b + 5)*n + 3
def queries (n b : ℕ) := calls s b * n

def run (w p n b : ℕ) :=
  runRand w ((generate s).program 0) (time s n b) (.running ⟨0,start p n b⟩)

def observe (p n b : ℕ) : RandCfg 11 → Buffer n b
  | .halted _ t => words p n b t
  | _ => default

theorem law (fit : Fits w (p+n)) (wide : Fits w (2^b)) :
    ExecRandLaw w (generate s) (start p n b) (Written p n b (start p n b))
      ((per s b+5)*n+2) (queries s n b) (words p n b) (PMF.uniformOfFintype (Buffer n b)) := by
  have h := generate_law s fit wide n (start p n b) ⟨rfl,rfl,rfl,rfl⟩ rfl rfl
    (Nat.zero_add _) (fun i hi => (Nat.not_lt_zero i hi).elim)
  have eq : mask p n b (start p n b) = id := by
    funext u i
    exact ite_eq_right (Nat.not_lt_zero _)
  rwa [eq,PMF.map_id] at h

/-- The actual flat program halts on all branches. Its buffer is uniform
on the whole function space and only the stated bound is ever queried. -/
theorem supply (fit : Fits w (p+n)) (wide : Fits w (2^b)) :
    (run s w p n b).IsQueryBounded (queries s n b) ∧
    OracleComp.QueriesSatisfy (· = bound s b) (run s w p n b) ∧
    (∀ cfg ∈ (run s w p n b).support, ∃ t, cfg = .halted 0 t ∧ Written p n b (start p n b) t) ∧
    (run s w p n b).eval.map (observe p n b) = PMF.uniformOfFintype (Buffer n b) := by
  have h := law s fit wide
  obtain ⟨_,count,post,out⟩ := h.program 0 (T' := time s n b) le_rfl (observe p n b)
    (fun _ _ => rfl)
  refine ⟨count,?_,?_,out⟩
  · obtain ⟨m,exec,_,cost,_⟩ := h
    unfold run
    rw [exec.runRand_program 0 (T := time s n b) (fun z hz => Nat.succ_le_succ (cost z hz).2),
      OracleComp.queriesSatisfy_map_iff]
    cases s
    · exact ExecRand.queriesSatisfy_eq_of_usesRandSrc exec (s := 5) rfl (by decide) (by decide)
    exact ExecRand.queriesSatisfy_eq_of_usesRandSrc exec (s := 1) rfl (by decide) (by decide)
  intro cfg hc
  obtain ⟨t,eq,done⟩ := post cfg hc
  exact ⟨t,by rwa [done.1] at eq,done⟩

end
end RAMLib.Words
