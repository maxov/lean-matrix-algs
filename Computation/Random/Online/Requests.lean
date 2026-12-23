module
public import Computation.Random.Online.Continuation

/-!
# Worst-case queries for a random table between CPU blocks

A counted table fill makes at most one source request per slot. This
holds for every clock, including paths where the CPU suffix later faults
or fails to terminate. Charge the underlying queries of each request.
-/
@[expose] public section
noncomputable section
namespace RAMLib.Online
open Cslib Flat

variable {σ α : Type} {s : Source} {step : σ → Action s σ α} {x y : σ} {m n : ℕ}

def QueryLimit (step : σ → Action s σ α) (x : σ) (n : ℕ) :=
  ∀ t, (run step t x).IsQueryBounded n

namespace QueryLimit

theorem next (e : step x = .next y) (h : QueryLimit step y n) :
    QueryLimit step x n := by
  intro t
  cases t with
  | zero => rw [run]; exact .pure _ _
  | succ t =>
    rw [run,e]
    exact (OracleComp.isCostBounded_map_iff ..).mpr (h t)

theorem chain (path : Relation.RelatesInSteps (fun a b => step a = .next b) x y m)
    (h : QueryLimit step y n) : QueryLimit step x n := by
  induction path using Relation.RelatesInSteps.head_induction_on with
  | hrefl => exact h
  | hhead first _ ih => exact next first ih

theorem draw {k : s.Digit → σ} (e : step x = .draw k)
    (h : ∀ d, QueryLimit step (k d) n) : QueryLimit step x (s.calls+n) := by
  intro t
  cases t with
  | zero => rw [run]; exact .pure _ _
  | succ t =>
    rw [run,e]
    simp only
    split
    · exact s.bounded.1.bind (fun d => (OracleComp.isCostBounded_map_iff ..).mpr (h d _))
    exact .pure _ _

end QueryLimit

variable {r pc p U : ℕ} {program : Program r} {a : Fin 6 ↪ Fin r} {x y : Data r}

theorem Flat.Quiet.queryLimit {x : Flat.State r} (quiet : Quiet program pc) (le : pc ≤ x.1) :
    QueryLimit (Flat.step s program) x 0 := by
  intro t
  induction t generalizing x with
  | zero => rw [run]; exact .pure _ _
  | succ t ih =>
    have ok := quiet.step (s := s) le
    rw [run]
    cases e : Flat.step s program x with
    | next b =>
      rw [e] at ok
      exact (OracleComp.isCostBounded_map_iff ..).mpr (ih ok)
    | draw k => rw [e] at ok; contradiction
    | halt _ | fault => exact .pure _ _

namespace Buffer
open RAMLib.Algebraic

theorem fill_limit (h : Input s a p n x) (place : Placed s program pc (fill a))
    (quiet : Quiet program (pc+(fill a).size)) :
    QueryLimit (Flat.step s program) (pc,x) (s.calls*n) := by
  have guard (i) (t : Fin n → s.Digit) (z) (ok : Prefix s a p x i t z) :
      (belowLength (a 0) (a 1)).eval s.width z = some (decide (i < n)) := by
    have room := h.room
    have le := ok.le
    exact wordLt_eval (by omega) (by omega) ok.idx ((ok.keep 1 (by simp)).trans h.len)
  suffices count : ∀ j i, i+j = n → ∀ (t : Fin n → s.Digit) z, Prefix s a p x i t z →
      QueryLimit (Flat.step s program) (pc,z) (s.calls*j) by
    exact count n 0 (Nat.zero_add _) (fun _ => 0) x
      ⟨Nat.zero_le _,h.idx,fun _ _ _ _ => rfl,fun _ no => (Nat.not_lt_zero _ no).elim,fun _ _ => rfl⟩
  intro j
  induction j with
  | zero =>
    intro i eq t z ok
    rw [Nat.mul_zero]
    exact QueryLimit.chain (place.exit ((guard i t z ok).trans (by simp [show i = n by omega])))
      (quiet.queryLimit le_rfl)
  | succ j ih =>
    intro i eq t z ok
    have lt : i < n := by omega
    rw [Nat.mul_succ,Nat.add_comm]
    refine QueryLimit.next (place.enter ((guard i t z ok).trans (by simp [lt]))) ?_
    apply QueryLimit.draw place.body.left.request
    intro d
    obtain ⟨u,⟨l,_,go⟩,out⟩ := save_spec h ⟨i,lt⟩ t ok d
    apply QueryLimit.chain (place.body.right.cpu go)
    have back := QueryLimit.next place.back (ih (i+1) (by omega) _ u out)
    simpa only [Block.size,← Nat.add_assoc] using back

theorem pipeline_budget {c d : CPU r} (exec : GenericRAM.ExecWithin s.width c x y U)
    (h : Input s a p n y) (fit : (pipeline c a d).size < 2^s.width) (out : Fin r) (clock : ℕ) :
    (run (Flat.step s ((pipeline c a d).program out)) clock (0,x)).IsQueryBounded (s.calls*n) := by
  have place := Placed.top (s := s) (pipeline c a d) out fit
  obtain ⟨j,_,go⟩ := exec
  exact QueryLimit.chain (place.left.left.cpu go) (fill_limit h place.left.right
    (by simpa only [pipeline,after,Block.size,zero_add] using quiet_cpu (after c a) d out)) clock

end Buffer
end RAMLib.Online
