import Algorithms.Solvers.BoxSimplex.Pass

/-! A full resident predictor-corrector step. Use the same gradient for
both box responses in a stage and keep the base energy for all entropy
updates in that stage. Averages are accumulated in place. -/
noncomputable section
namespace RAMLib.BoxSimplex.Pages
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Kernel

private def twice : Scalar (fun x _ => 2*x) where
  code := .op (.alu .add 8 ![8,8])
  cost := 1
  correct := binary_one rfl (by intro w d x y u v; rw [two_mul]; exact exec_add u u)

private def shift (a : ℚ) : Scalar (fun x _ => -x/(a:ℝ)) where
  code := .seq (.op (.const 10 (.rational (-a⁻¹)))) (.op (.alu .mul 8 ![8,10]))
  cost := 2
  correct := by
    refine ⟨rfl,?_⟩
    intro w s x y u v
    have ex : Exec (M := real) w (.seq (.op (.const 10 (.rational (-a⁻¹)))) (.op (.alu .mul 8 ![8,10]))) s _ 2 :=
      (exec_rational w (-a⁻¹)).seq (exec_mul (x := x) (y := ((-a⁻¹ : ℚ):ℝ)) (by exact u) rfl)
    refine ⟨_,ex,?_,Frame.scratch ex.within _ rfl⟩
    simp [Data.set,div_eq_mul_inv]

private def damp (correct : Bool) : Action :=
  if correct then
    ⟨fun _ x y => -(x-y)/32,(Scalar.sub.bind (shift 32)).code,3,fun i => by
      have h := PairOp.of_binary (Scalar.sub.bind (shift 32)).correct (.inr (i:ℝ)) (.inr 1)
      norm_num only [Rat.cast_ofNat] at h
      exact h⟩
  else
    ⟨fun _ x y => -(x-y)/16,(Scalar.sub.bind (shift 16)).code,3,fun i => by
      have h := PairOp.of_binary (Scalar.sub.bind (shift 16)).correct (.inr (i:ℝ)) (.inr 1)
      norm_num only [Rat.cast_ofNat] at h
      exact h⟩

private def prepare (i : Fin 14) : List Pass :=
  [.mul false i,.x (.of Scalar.add) 0 14 4,
   .adj false i.castSucc,.y (.of (Scalar.add.bind Scalar.neg)) 0 14 4,
   .mul true 1,.x (.of (twice.bind Scalar.mul)) 1 14 14,.x (.of Scalar.sub) 4 14 5,
   .x (.of Scalar.square) 1 1 9,.adj true 9,.y (.of Scalar.left) 14 14 5]

private def respond (i : Fin 14) (k : Idx) : List Pass :=
  [.mul true i,.x (.of Kernels.response) 5 14 k]

private def reweight (correct : Bool) (px py t k : Idx) : List Pass :=
  [.x (.of Scalar.square) px px 9,.adj true 9,
   .y (.of Scalar.add) 4 14 9,.y (damp correct) 9 5 9,.exponential 9,
   .y (.of Scalar.div) 1 py 10,.y (.of Scalar.mul) 10 9 9,
   .y (.of Scalar.mul) t 9 k,.normalize k]

private def predictor :=
  prepare 1 ++ respond 1 6 ++ reweight false 6 1 1 3 ++ respond 3 3

private def corrector :=
  prepare 3 ++ respond 6 6 ++ reweight true 6 6 6 7 ++ respond 7 7 ++ reweight true 7 7 6 6

private def first := predictor ++ [.x blend 2 3 2,.y blend 2 3 2]
private def last := corrector ++ [.x (.of Scalar.left) 7 7 1,.y (.of Scalar.left) 7 7 1]

def turn := first ++ last

variable {X Y : Type} [Fintype X] [Fintype Y]
variable (A : X → Y → ℝ) (m l : ℕ) (d : Buffers X Y)

def Buffers.atPoint (d : Buffers X Y) (i : Idx) : Point X Y := ⟨d.x i,d.y i⟩

def Buffers.state (d : Buffers X Y) : State X Y := ⟨d.atPoint 1,d.y 6⟩

private theorem first_eval :
    let u := evaluate A m l d first
    let p := predictAt A (d.y 0) (d.x 0) (factor m) d.state
    u.x 0 = d.x 0 ∧ u.y 0 = d.y 0 ∧ u.state = d.state ∧ u.atPoint 3 = p ∧
      u.atPoint 2 = BoxSimplex.average l (d.atPoint 2) p := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem last_eval :
    let u := evaluate A m l d last
    let g := gradient A (d.y 0) (d.x 0) (d.atPoint 3)
    u.x 0 = d.x 0 ∧ u.y 0 = d.y 0 ∧ u.atPoint 2 = d.atPoint 2 ∧
      u.state = ⟨BoxSimplex.forward A g d.state.z (factor m) 32 d.state.t,
        auxiliary A g d.state.z (factor m) 32 d.state.t⟩ := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem turn_eval :
    let u := evaluate A m l d turn
    u.x 0 = d.x 0 ∧ u.y 0 = d.y 0 ∧
      u.state = step A (d.y 0) (d.x 0) (factor m) d.state ∧
      u.atPoint 2 = BoxSimplex.average l (d.atPoint 2)
        (predictAt A (d.y 0) (d.x 0) (factor m) d.state) := by
  have eq : evaluate A m l d turn = evaluate A m l (evaluate A m l d first) last :=
    List.foldl_append
  rw [eq]
  obtain ⟨b,c,s,p,q⟩ := first_eval A m l d
  obtain ⟨b',c',q',s'⟩ := last_eval A m l (evaluate A m l d first)
  rw [b,c,p,s] at s'
  exact ⟨b'.trans b,c'.trans c,s',q'.trans q⟩

theorem turn_cost (r c z m : ℕ) :
    cost r c z m turn = 230*r + 348*c + 240*z + 24*c*m + 776 := by
  simp only [cost,turn,first,last,predictor,corrector,prepare,respond,reweight,
    List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Pass.cost,Action.of,Scalar.add,Scalar.mul,Scalar.sub,Scalar.div,Scalar.neg,
    Scalar.square,Scalar.left,Scalar.bind,twice,Kernels.response,blend,damp,ite_true,
    Bool.false_eq_true,ite_false]
  ring

end RAMLib.BoxSimplex.Pages
