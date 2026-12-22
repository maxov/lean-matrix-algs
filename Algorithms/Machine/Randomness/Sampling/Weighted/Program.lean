module
public import Algorithms.Machine.Randomness.Sampling.Weighted.Prepare

/-! Return none when the supplied dyadic cell straddles a boundary.
The caller can resolve this outcome by extending the word. -/
@[expose] public section
namespace RAMLib.Weighted
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic RAMLib.Random
open Sampler (D Block)
noncomputable section
variable {w d i R : ℕ} {s t : D} {v : Fin d → ℝ} {z : Fin R}

def flag : Block :=
  .branch (.test .lt ![11,8]) (.op (.const 9 (.word 0))) (.op (.const 9 (.word 1)))

variable (v : Fin d → ℝ) (nn : ∀ i, 0 ≤ v i) (pos : 0 < ∑ i, v i) (z : Fin R)

theorem flag_spec (j : Fin d) (hi : upper v z ≤ cumulative v (j.val+1))
    (lo : cumulative v j.val < upper v z)
    (h : Scan v (j.val+1) s) (target : s.regs 11 = .inr (lower v z))
    (ptr : s.regs 10 = .inl (2+d)) (fit : 2+d+1 < 2^w) :
    ∃ t, ExecWithin w flag s t 3 ∧ t.regs 1 = .inl 1 ∧ t.regs 10 = .inl (2+d) ∧
      Sampler.returned t w ((weighted v nn pos).certify z) := by
  obtain ⟨idx,prev⟩ := h.prev j.val rfl
  have cmp := lt_eval w target prev
  rw [at_crossing v nn pos z j hi lo]
  split
  · next bad =>
    have ex : Exec w flag s (s.set 9 (.inl 0)) 2 :=
      .branch_pos (cmp.trans (by simp [bad])) (exec_word (Nat.two_pow_pos _))
    exact ⟨_,ex.within.mono (by decide),h.one,ptr,rfl,j.val,by omega,idx,by simp⟩
  · next ok =>
    have ex : Exec w flag s (s.set 9 (.inl 1)) 3 :=
      .branch_neg (cmp.trans (by simp [ok])) (exec_word (by omega))
    exact ⟨_,ex.within,h.one,ptr,rfl,j.val,by omega,idx,by simp_all⟩

def program : Block :=
  .seq beginScan <| .seq total <| .seq thresholds <| .seq seek (.seq flag Sampler.save)

def result := ((weighted v nn pos).certify z).map Fin.val

theorem execute (h : OutputsSlice s.mem 0 (front v R)) (zero : s.regs 0 = .inl 0)
    (src : s.mem (2+d) = .inl z.val) (fit : 2+d+1 < 2^w) (wide : R < 2^w)
    (pc : program.size < 2^w) :
    ∃ j, ExecutesSlice (M := real) w (program.program 10) ⟨0,s⟩
      (Sampler.output.encode (result v nn pos z)) j ∧ j ≤ 16*d+29 := by
  obtain ⟨a,init,ha,alpha,ma⟩ := begin_spec h zero fit
  obtain ⟨b,sum,hb,mb⟩ := total_spec ha (by omega : 2+d < 2^w)
  obtain ⟨c,set,hc,right,left,ptr⟩ := thresholds_spec (z := z) hb
    ((congrFun mb _).trans alpha) (by rw [mb,ma,src]) fit wide
  obtain ⟨i,hi,lo⟩ := crossing v pos z
  obtain ⟨e,walk,he⟩ := seek_spec hc right (by omega : 2+d < 2^w) i hi lo (i.val+1) (by omega)
  have fr := Frame.scratch walk.within {3,5,6,8,9} (by decide)
  obtain ⟨f,test,one,dst,out⟩ := flag_spec v nn pos z i hi (lo _ le_rfl) he
    ((fr.reg 11 (by decide)).trans left) ((fr.reg 10 (by decide)).trans ptr) fit
  obtain ⟨t,save,done,_⟩ := Sampler.save_spec one dst fit out
  obtain ⟨j,bound,run⟩ := init.within.seq (sum.within.seq (set.within.seq
    (walk.within.seq (test.seq save.within))))
  exact ⟨j+1,done.halt run pc,by omega⟩

end
end RAMLib.Weighted
