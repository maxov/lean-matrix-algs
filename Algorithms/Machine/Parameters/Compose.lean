module
public import Algorithms.Machine.Parameters.Eval

/-! Compose fixed parameter computations. After storing the left operand
we run the right computation one register higher. The combining operation
can itself be a polylogarithmic time routine. -/
@[expose] public section
noncomputable section
namespace RAMLib.Parameters
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic Growth
variable {α : Type} {p : ℕ} {E : Context α p} {a b v : α → Cell}

theorem Computes.binary (left : Computes E a) (right : Computes E b)
    (k : ℕ) (op : ∀ (r d : ℕ), ∀ room : d+1+k < r, ∃ c : CPU r,
      ∀ x w, width (E.size x) k ≤ w → ∀ s : State r,
        s.regs ⟨d,by omega⟩ = a x → s.regs ⟨d+1,by omega⟩ = b x →
        ∃ t, ExecWithin w c s t (time (E.size x) k) ∧ t.regs ⟨d,by omega⟩ = v x ∧ Keeps d s t) :
    Computes E v := by
  obtain ⟨i,hi⟩ := left
  obtain ⟨j,hj⟩ := right
  let l := i+j+k+2
  refine ⟨l,fun r base dst before room => ?_⟩
  obtain ⟨c,hc⟩ := hi r base dst before (by unfold l at room; omega)
  obtain ⟨d,hd⟩ := hj r base (dst+1) (by omega) (by unfold l at room; omega)
  obtain ⟨e,he⟩ := op r dst (by unfold l at room; omega)
  refine ⟨.seq (.seq c d) e,fun x w wide s input => ?_⟩
  obtain ⟨t,first,va,ft⟩ := hc x w ((width_mono (by unfold l; omega : i ≤ l)).trans wide) s input
  obtain ⟨u,second,vb,fu⟩ := hd x w ((width_mono (by unfold l; omega : j ≤ l)).trans wide) t
    (input.keep ft before)
  obtain ⟨z,last,value,fz⟩ := he x w ((width_mono (by unfold l; omega : k ≤ l)).trans wide) u
    ((fu.reg _ (Nat.lt_succ_self _)).trans va) vb
  refine ⟨z,((first.seq second).seq last).mono ?_,value,
    (ft.trans (fu.mono (Nat.le_succ _))).trans fz⟩
  apply le_trans (Nat.add_le_add_right (time_add (i := i) (j := j) (k := i+j+1) (by omega) (by omega)) _)
  exact time_add (by unfold l; omega) (by unfold l; omega)

/-- For short operations a single polynomial bound on the largest operand
or result suffices. -/
theorem Computes.short (left : Computes E a) (right : Computes E b)
    {f : α → ℕ} (bound : Polynomial E.size f)
    (op : ∀ {r} (i j : Fin r), ∃ c : CPU r, ∀ x w, f x < 2^w → ∀ s : State r,
      s.regs i = a x → s.regs j = b x →
      ExecWithin w c s (s.set i (v x)) 4) :
    Computes E v := by
  obtain ⟨k,hk⟩ := fits bound
  apply left.binary right (k+4)
  intro r d room
  let i : Fin r := ⟨d,by omega⟩
  let j : Fin r := ⟨d+1,by omega⟩
  obtain ⟨c,hc⟩ := op i j
  refine ⟨c,fun x w wide s va vb => ?_⟩
  have fit := hk x w ((width_mono (Nat.le_add_right ..)).trans wide)
  exact ⟨_,(hc x w fit s va vb).mono (const_le_time (by omega)),by simp [i,Data.set],
    Keeps.set s i _⟩

end RAMLib.Parameters
