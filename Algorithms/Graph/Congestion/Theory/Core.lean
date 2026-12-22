import Algorithms.Graph.Congestion.Theory.Peel

/-! Remove zero-capacity edges and any chosen isolated vertices before
calling an algorithm that requires positive capacities. The endpoints
of every retained edge and the order of its orientation are unchanged. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [Fintype E] (G : Network V E) (U : Finset V)

def Supported := ∀ i ∈ live G.cap, G.src i ∈ U ∧ G.dst i ∈ U

variable {G U}

def core (h : G.Supported U) : Network U (live G.cap) where
  src i := ⟨G.src i,(h i i.property).1⟩
  dst i := ⟨G.dst i,(h i i.property).2⟩
  cap i := G.cap i
  nonneg i := G.nonneg i

theorem core_pos (h : G.Supported U) (i : ↥(live G.cap)) : 0 < (Network.core h).cap i :=
  lt_of_le_of_ne (G.nonneg i) ((mem_live _ _).mp i.property).symm

variable (G)
open Classical in
def pad (f : ↥(live G.cap) → ℝ) (i : E) := if m : i ∈ live G.cap then f ⟨i,m⟩ else 0

theorem pad_at (f : ↥(live G.cap) → ℝ) (i : ↥(live G.cap)) :
    G.pad f i.val = f i := by simp [pad,i.property]

variable {G} {k : ℝ} {f : E → ℝ}

theorem Bounded.vanish (bd : G.Bounded f k) (i : E) (no : i ∉ live G.cap) : f i = 0 := by
  have z : G.cap i = 0 := by simpa using no
  exact abs_nonpos_iff.mp (by simpa [z] using bd i)

variable [DecidableEq V]

theorem core_net (h : G.Supported U) (bd : G.Bounded f k) (x : ↥U) :
    (Network.core h).net (fun i => f i) x = G.net f x := by
  let term i := G.column i x * f i
  have eq : (∑ i ∈ live G.cap, term i) = G.net f x :=
    sum_subset (subset_univ _) fun i _ no => by simp [term,bd.vanish i no]
  rw [← eq, sum_subtype (p := fun i => i ∈ live G.cap) _ (fun _ => Iff.rfl)]
  exact sum_congr rfl fun i _ => by simp [core,term,column,Subtype.ext_iff]

theorem core_cut (h : G.Supported U) (S : Finset V) :
    (Network.core h).cut (S.subtype (· ∈ U)) = G.cut S := by
  let term i := |G.cross S i| * G.cap i
  have eq : (∑ i ∈ live G.cap, term i) = G.cut S := by
    apply sum_subset (subset_univ _)
    intro i _ no
    simp [term,show G.cap i = 0 by simpa using no]
  rw [← eq,sum_subtype (p := fun i => i ∈ live G.cap) _ (fun _ => Iff.rfl)]
  exact sum_congr rfl fun i _ => by simp [core,term,cross]

theorem Routes.core {d : V → ℝ} (r : G.Routes d k) (h : G.Supported U) :
    (Network.core h).Routes (fun v => d v) k := by
  obtain ⟨f,eq,bd⟩ := r
  exact ⟨_,funext fun v => (core_net h bd v).trans (congrFun eq v),fun i => bd i⟩

variable {s t : ↥U} {a : ℝ}

theorem Fair.core {S : Finset V} (h : G.Supported U) (r : G.Fair s t a S f) :
    (Network.core h).Fair s t a (S.subtype (· ∈ U)) (fun i => f i) := by
  obtain ⟨q,eq⟩ := r.conserves
  refine ⟨⟨mem_subtype.mpr r.sep.1,fun m => r.sep.2 (mem_subtype.mp m)⟩,
    fun i => r.feasible i,⟨q,funext fun v => ?_⟩,fun i => ?_⟩
  · rw [core_net h r.feasible,eq]
    simp only [pair,Subtype.ext_iff]
  simpa [Network.core,cross] using r.across i

theorem Fair.pad {g : ↥(live G.cap) → ℝ} {S : Finset ↥U} {h : G.Supported U}
    (r : (Network.core h).Fair s t a S g) :
    G.Fair s t a (S.image Subtype.val) (G.pad g) := by
  have mem (v : ↥U) : v.val ∈ S.image Subtype.val ↔ v ∈ S :=
    ⟨fun p => by obtain ⟨y,m,e⟩ := mem_image.mp p; exact Subtype.ext e ▸ m,mem_image_of_mem _⟩
  have bd : G.Bounded (G.pad g) 1 := by
    intro i
    by_cases hi : i ∈ live G.cap
    · rw [G.pad_at g ⟨i,hi⟩]
      exact r.feasible ⟨i,hi⟩
    simp [Network.pad,hi,G.nonneg i]
  obtain ⟨q,eq⟩ := r.conserves
  refine ⟨⟨(mem s).mpr r.sep.1,mt (mem t).mp r.sep.2⟩,bd,⟨q,?_⟩,?_⟩
  · funext v
    by_cases hv : v ∈ U
    · let x : ↥U := ⟨v,hv⟩
      have z := core_net h bd x
      simp only [pad_at,eq] at z
      exact z.symm.trans (by simp only [pair,Subtype.ext_iff,x])
    have ns : s.val ≠ v := by rintro rfl; exact hv s.property
    have nt : t.val ≠ v := by rintro rfl; exact hv t.property
    rw [show pair s.val t.val q v = 0 by simp [pair,ns,nt]]
    apply sum_eq_zero
    intro i _
    by_cases hi : i ∈ live G.cap
    · have src : G.src i ≠ v := by rintro rfl; exact hv (h _ hi).1
      have dst : G.dst i ≠ v := by rintro rfl; exact hv (h _ hi).2
      simp [column,src,dst]
    rw [bd.vanish i hi,mul_zero]
  intro i
  by_cases hi : i ∈ live G.cap
  · let e : ↥(live G.cap) := ⟨i,hi⟩
    have z : G.cross (S.image Subtype.val) i = (Network.core h).cross S e := by
      unfold cross
      simp only [← mem ((Network.core h).src e),← mem ((Network.core h).dst e)]
      rfl
    rw [z,G.pad_at g e]
    exact r.across e
  simp [bd.vanish i hi,show G.cap i = 0 by simpa using hi]

end GraphAlgorithms.Congestion.Network
