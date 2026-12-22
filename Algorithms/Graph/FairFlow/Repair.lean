import Algorithms.Graph.FairFlow.Theory.Boost
import Algorithms.Graph.FairFlow.BoostStep

/-! Execute geometric correction in constant many pages. The invariant equates the target flow with the sum of the saved prefix and a scaled solve on the remaining residual. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {L : ℕ} {c κ : ℝ}

variable [DecidableEq E]

def Pending (G : Network V E) (C : I → Finset V) (T L w a : ℕ) (f : E → ℝ) (i : ℕ) (s : Machine) :=
  Inputs G C T w a s ∧ ∃ c r g, Factors G a L c s ∧ Stored a s 5 (COO.flatten r) ∧
    Stored a s 6 (COO.flatten g) ∧ g+c • G.boost C T (L-i) r = f

theorem Pending.tick (h : Pending G C T L w a f i s) (v : ℝ) :
    Pending G C T L w a f i (put s 62 v) := by
  obtain ⟨h,c,r,g,k,src,acc,eq⟩ := h
  exact ⟨h.put_field (by decide) _,_,_,_,k.tick _,src.put_field _ _,acc.put_field _ _,eq⟩

theorem Pending.next (h : Pending G C T L w a f i s) (lt : i < L) :
    ∃ t, Clock.Checked w improve s t (time G C T+extra G) (space G C a+extra G) ∧
      Pending G C T L w a f (i+1) t ∧ get t 62 = get s 62 ∧ PageRange a s t 60 16 20 ∧
        ∀ l, 64+32*a ≤ l → t.mem l = s.mem l := by
  obtain ⟨h,c,r,g,k,src,acc,eq⟩ := h
  obtain ⟨t,run,h',k',res,sum,idx,fr,mem⟩ := improve_spec h k src acc
  refine ⟨t,run,⟨h',_,_,_,k',res,sum,?_⟩,idx,fr,mem⟩
  rw [← eq,show L-i = L-(i+1)+1 by omega,boost]
  funext j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

def setup : Workspace.Program := .seq (rescale 34 56 5) (fill 35 37 6)

theorem setup_spec (h : Inputs G C T w a s) (k : Factors G a L κ s)
    (inv : get s 56 = .inr κ⁻¹) (src : Stored a s 5 (COO.flatten d)) :
    ∃ t, ExecWithin w setup s t (setupTime G) ∧
      Pending G C T L w a (G.repairFlow C T L d κ) 0 t ∧ PageRange a s t 60 16 20 := by
  obtain ⟨u,run,scaled,e⟩ := rescale_spec h.ready h.vertices inv src
  have g := h.before (e.before le_rfl) (by decide)
  obtain ⟨t,last,z,l⟩ := fill_spec g.ready g.edges g.zero g.capacities.size 6
  refine ⟨_,run.seq last,⟨g.before (l.before le_rfl) (by decide),κ,fun v => κ⁻¹*d v,0,
    (k.update e (by decide)).update l (by decide),l.vector scaled (by decide),z,?_⟩,
    ((PageRange.refl s 60 16 20).write e (by decide)).write l (by decide)⟩
  rw [zero_add]
  rfl

def repair : Workspace.Program := .seq (.seq setup (counted 61 38 62 improve)) ForestScan.finish

def repairSpace (G : Network V E) (C : I → Finset V) (a : ℕ) :=
  setupTime G + (1+((64+32*a)+(space G C a+extra G+1+2))) + finishTime G

theorem repair_spec (h : Inputs G C T w a s) (k : Factors G a L κ s)
    (inv : get s 56 = .inr κ⁻¹) (src : Stored a s 5 (COO.flatten d)) :
    ∃ t, Clock.Checked w repair s t (repairTime G C T L) (repairSpace G C a) ∧
      Inputs G C T w a t ∧ Stored a t 6 (COO.flatten (G.repairFlow C T L d κ)) ∧
      PageRange a s t 60 16 20 := by
  obtain ⟨u,start,init⟩ := setup_spec h k inv src
  let J i t := Pending G C T L w a (G.repairFlow C T L d κ) i t ∧ PageRange a s t 60 16 20
  obtain ⟨t,loop,⟨h',c,r,g,k',d',acc,eq⟩,keep⟩ :=
    checked_counted (n := L) (body := improve) (a := a)
      (b := time G C T+extra G) (B := space G C a+extra G)
      61 38 62 J init (by
        rintro i t ⟨⟨h,_,_,_,k,_⟩,_⟩
        exact ⟨k.limit,h.one⟩) (fun _ _ z v => ⟨z.1.tick v,z.2.set (by decide) v⟩) (by
          intro i d z lt _
          obtain ⟨v,run,next,idx,fr,safe⟩ := z.1.next lt
          exact ⟨v,run,⟨next,z.2.trans fr⟩,idx,safe⟩)
  obtain ⟨v,last,out,fr,save⟩ := ForestScan.finish_spec h' k'.forest k'.scale d' acc
  rw [Nat.sub_self,boost] at eq
  rw [eq] at out
  exact ⟨_,(loop.prepend start).appendWithin last,h'.before fr le_rfl,out,keep.trans save⟩

end GraphAlgorithms.Congestion.Network.Balance
