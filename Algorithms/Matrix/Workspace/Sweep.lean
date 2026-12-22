import Algorithms.Machine.Algebraic.Select
import Algorithms.Matrix.Sparse.Theory.Groups
import Algorithms.Matrix.Order.CutLevel
import Algorithms.Matrix.Workspace.Pointwise
import Algorithms.Matrix.Workspace.Band
import Algorithms.Matrix.Workspace.Scalar

/-! Compute a threshold on signed weights and overwrite the tournament with its membership mask. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

variable {V : Type} [Fintype V] [DecidableEq V] {f d : V → ℝ}

def atMost : Block :=
  .seq (.op (.const 8 (.rational 1))) (setBitIf (.test .lt ![7,9]) 8 false)

theorem atMost_spec (c : ℝ) (d : ℕ ⊕ ℝ) :
    PairOp atMost (.inr c) d (fun _ y => if y ≤ c then 1 else 0) 3 := by
  refine ⟨by decide,?_⟩
  intro w s x y coeff _ _ right
  let u := s.set 8 (.inr 1)
  have test := lt_eval w (show u.regs 7 = .inr c from coeff) (show u.regs 9 = .inr y from right)
  obtain ⟨t,ex,out,_⟩ := setBitIf_spec false test (show u.regs 8 = .inr 1 from rfl)
  have run : Exec w atMost s t 3 := exec_one.seq ex
  exact ⟨t,run,by simpa [← not_le,ite_not] using out,Frame.scratch run.within _ (by decide)⟩

def level (p : Slot) (i j k : Page) : Program :=
  scalar [(0,32),(1,33),(2,p),(7,slot i),(4,slot k),(17,slot j)] Tournament.cutLevel 22 58

theorem level_spec (h : Ready w a s) (len : get s p = .inl (Fintype.card V))
    (keys : Stored a s i (-COO.flatten f)) (mass : Stored a s j (COO.flatten d))
    (ik : i < k) (jk : j < k) (size : 4*Fintype.card V+1 ≤ a) :
    ∃ u c, ExecWithin w (level p i j k) s (put u 58 c) (6+Tournament.cutTime (Fintype.card V)+1) ∧
      (∀ v, -f v ≤ c ↔ v ∈ (Order.negativePrefix f d Finset.univ).1) ∧ Changed a s u k := by
  have wide := h.fit
  have safe := h.room k
  have := apart a ik
  have := apart a jk
  obtain ⟨u,c,run,ok,regs,mem⟩ := scalar_where (b := Tournament.cutTime (Fintype.card V))
    (args := [(0,32),(1,33),(2,p),(7,slot i),(4,slot k),(17,slot j)])
    (body := Tournament.cutLevel) (src := 22)
    (fun c => ∀ v, -f v ≤ c ↔ v ∈ (Order.negativePrefix f d Finset.univ).1)
    h 58 (by simp only [List.map_cons,List.map_nil]; decide)
    (fun mem => ∀ l, l < base a k ∨ base a k+a ≤ l → mem l = s.mem l) (by
      intro m mem setup
      simp only [List.map_cons,List.map_nil,List.cons.injEq,h.one,h.ptr,h.zero] at setup
      obtain ⟨z,o,num,left,out,right,_⟩ := setup
      obtain ⟨t,run,⟨π,mono,ans⟩,fr⟩ := Tournament.cutLevel_spec (w := w) (x := COO.flatten f)
        (d := COO.flatten d) ⟨⟨o,num.trans len⟩,z,out,left,by omega,by omega,by omega⟩
        (fun l => (congrFun mem _).trans (keys.data l))
        (fun l => (congrFun mem _).trans (mass.data l)) right (by omega)
      refine ⟨t,run,⟨_,ans,?_⟩,fun l hl => (fr _ (by omega)).trans (congrFun mem _)⟩
      intro v
      have eq := Order.cutoff_equiv f d (π.trans (Fintype.equivFin V).symm) mono v
      erw [← Order.cutoff_map f d (Fintype.equivFin V).symm,List.map_ofFn]
      exact eq)
  exact ⟨u,c,run,ok,regs,mem⟩

def sweep (p : Slot) (i j k : Page) : Program :=
  .seq (level p i j k) (zip p 58 58 i i k atMost)

def sweepTime (n : ℕ) := (6+Tournament.cutTime n+1)+(10+n*(3+9))

theorem sweep_spec (h : Ready w a s) (len : get s p = .inl (Fintype.card V))
    (keys : Stored a s i (-COO.flatten f)) (mass : Stored a s j (COO.flatten d))
    (lo : p < 58) (ik : i < k) (jk : j < k) (size : 4*Fintype.card V+1 ≤ a) :
    ∃ t, ExecWithin w (sweep p i j k) s t (sweepTime (Fintype.card V)) ∧ Band a s t 58 58 k ∧
      Stored a t k (COO.flatten (fun v => if v ∈ (Order.negativePrefix f d Finset.univ).1 then 1 else 0)) := by
  obtain ⟨u,c,run,eq,fr⟩ := level_spec h len keys mass ik jk size
  have e := ((fr.before le_rfl).band 58 58).set le_rfl le_rfl c
  have input := e.vector keys ik
  obtain ⟨t,ex,out,last⟩ := zip_spec (k := k)
    (v := COO.flatten (fun v => if v ∈ (Order.negativePrefix f d Finset.univ).1 then 1 else 0))
    (atMost_spec c _) (e.ready (by decide) h) ((e.regs _ lo).trans len) input input
    (get_put u 58 c) (get_put u 58 c) (by funext; simp [COO.flatten,eq])
  exact ⟨t,run.seq ex,e.write last le_rfl,out⟩

end
end MatrixAlgorithms.Workspace
