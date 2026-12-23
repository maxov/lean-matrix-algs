import Algorithms.Cut.Common.Theory.FiniteSum
import Applications.Cut.Uniform.Analysis.Theory.Final

/-! Transport cuts, clipping and the simultaneous approximation guarantee
along independent vertex and edge numberings. The order of a side list
is retained so an incumbent can be transported in either direction. -/
noncomputable section
namespace UniformCut.Reindex
open Sides CutCertificate RealCut
variable {n m u v : ℕ} (a : Fin n ≃ Fin u) (b : Fin m ≃ Fin v)
local notation "V" => List.finRange n
local notation "E" => List.finRange m
local notation "U" => List.finRange u
local notation "D" => List.finRange v

include a in
theorem size : n = u := by simpa using Fintype.card_congr a

theorem balance (s : List (Fin n)) : bal ℝ U (s.map a) = bal ℝ V s := by
  simp only [bal,count,count_list,List.length_map,List.length_finRange,size a]

def side : Side ℝ V ≃ Side ℝ U where
  toFun S := ⟨S.val.map a,S.property.1.map a.injective,by rw [balance]; exact S.property.2⟩
  invFun S := ⟨S.val.map a.symm,S.property.1.map a.symm.injective,
    by rw [balance]; exact S.property.2⟩
  left_inv S := Subtype.ext (by simp [List.map_map,Function.comp_def])
  right_inv S := Subtype.ext (by simp [List.map_map,Function.comp_def])

@[simp] theorem mem (S : Side ℝ V) (i : Fin n) :
    a i ∈ (side a S).val ↔ i ∈ S.val := by
  change a i ∈ S.val.map a ↔ _
  simp

variable {src dst : Fin m → Fin n} {s d : Fin v → Fin u}
  {x : Fin m → ℝ} {y : Fin v → ℝ}
  (srcEq : ∀ e, s (b e) = a (src e)) (dstEq : ∀ e, d (b e) = a (dst e))
  (weight : ∀ e, y (b e) = x e)

include srcEq dstEq in
theorem connected (conn : Network.Connected E src dst) : Network.Connected D s d := by
  intro p h i hi j
  obtain ⟨i,rfl⟩ := a.surjective i
  obtain ⟨j,rfl⟩ := a.surjective j
  exact conn (p ∘ a) (fun e _ => by
    simpa [srcEq,dstEq] using h (b e) (List.mem_finRange _)) i hi j

include srcEq dstEq weight
theorem boundary (S : Side ℝ V) :
    cost D y s d (side a S).val = cost E x src dst S.val := by
  unfold cost Current.capacity
  rw [total_finRange,total_finRange,← b.sum_comp]
  simp [Current.incidence,Current.indicator,srcEq,dstEq,weight]

theorem expansion (S : Side ℝ V) :
    value U D y s d (side a S) = value V E x src dst S := by
  rw [value,value,boundary a b srcEq dstEq weight]
  exact congrArg (_ * ·⁻¹) (balance a S.val)

theorem sparsity_eq (S : Side ℝ V) :
    sparsity U D y s d (side a S) = sparsity V E x src dst S := by
  rw [sparsity,sparsity,boundary a b srcEq dstEq weight]
  simp only [count,count_list,List.length_finRange,show (side a S).val = S.val.map a from rfl,
    List.length_map,size a]

theorem accurate (S : Side ℝ V) (h : Accurate U D s d y (side a S)) :
    Accurate V E src dst x S := by
  have eq : loss V = loss U := by rw [size a]
  intro T
  simpa only [eq,expansion a b srcEq dstEq weight,sparsity_eq a b srcEq dstEq weight]
    using h (side a T)

theorem certificate {t : ℝ} {F : Side ℝ V} (h : Clipping.Certificate V E src dst x t F) :
    Clipping.Certificate U D s d y t (side a F) := by
  have nv : count ℝ U = count ℝ V := by rw [size a]
  have ne : count ℝ D = count ℝ E := by rw [size b]
  refine ⟨h.positive,?_,?_,by rw [nv,ne]; exact h.density⟩
  · intro S
    obtain ⟨S,rfl⟩ := (side a).surjective S
    rw [boundary a b srcEq dstEq weight]; exact h.threshold S
  rw [expansion a b srcEq dstEq weight,ne]
  exact h.fallback

include a in
omit srcEq dstEq in
theorem clipped (t : ℝ) (e : Fin m) :
    Clipping.clip U D t y (b e) = Clipping.clip V E t x e := by
  have nv : count ℝ U = count ℝ V := by rw [size a]
  have ne : count ℝ D = count ℝ E := by rw [size b]
  simp only [Clipping.clip,Clipping.floor,Clipping.ceiling,nv,ne,weight]

theorem covers {I : Type} {test : I → Side ℝ V} {K : ℝ}
    (h : ∀ S, Covers V (Start.cut V E x src dst S) (fun i => Start.cut V E x src dst (test i)) K) :
    ∀ S, Covers U (Start.cut U D y s d S)
      (fun i => Start.cut U D y s d (side a (test i))) K := by
  intro S z hz
  obtain ⟨S,rfl⟩ := (side a).surjective S
  have sum : total V (z ∘ a) = 0 := by
    rw [total_finRange] at hz ⊢
    exact (a.sum_comp z).trans hz
  obtain ⟨i,hi⟩ := h S (z ∘ a) sum
  have eq (T : Side ℝ V) : (Start.cut U D y s d (side a T)).eval z =
      (Start.cut V E x src dst T).eval (z ∘ a) := by
    simp only [Cut.eval,Start.cut,boundary a b srcEq dstEq weight]
    exact congrArg (_ * ·) (total_map T.val a z)
  exact ⟨i,by rw [eq,eq]; exact hi⟩

end UniformCut.Reindex
