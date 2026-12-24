import Algorithms.Solvers.SDP.Binary.Parameters

/-! Read the rational solution from the lifted coordinates and compile
the additional exact feasibility repair. -/
namespace MatrixAlgorithms.SDP.Binary
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM JointData Joint
open scoped RatTable

abbrev Output := List ℚ × ℚ × RatTable
abbrev encOutput := encProd (encList encRat) (encProd encRat RatTable.enc)

variable {d n : ℕ}

def report (a : Answer d n) : Output := (List.ofFn a.x,a.t,RowTable.ofMatrix a.Y)

def unpack (d n : ℕ) (w : List ℚ) : Output :=
  ((List.range d).map (fun i => w.getD (i+1) 0),w.getD 0 0,
    RowTable.tabulate n n (fun i j =>
      1/2 * (w.getD (JointData.raw d n i j) 0 + w.getD (JointData.raw d n j i) 0)))

def result (d n : ℕ) (w : Option (List ℚ)) : Output :=
  unpack d n (w.elim [] id)

private theorem get_eq (v : Fin d → ℚ) (i : Fin d) :
    (List.ofFn v).getD i.val 0 = v i := by simp [List.getD_eq_getElem?_getD]

theorem unpack_eq (w : Point d n ℚ) :
    unpack d n (List.ofFn w) = report (Answer.read w) := by
  unfold unpack report Answer.read
  rw [List.map_range_eq_ofFn]
  refine Prod.ext (congrArg List.ofFn (funext fun i => ?_)) (Prod.ext ?_ ?_)
  · change (List.ofFn w).getD (xi n i).val 0 = w (xi n i)
    exact get_eq w _
  · simp [List.getD_eq_getElem?_getD]
  · apply Rational.Binary.tabulate_ofMatrix
    intro i j
    change (1 / 2 : ℚ) * ((List.ofFn w).getD (yi d i j).val 0 +
      (List.ofFn w).getD (yi d j i).val 0) = _
    rw [get_eq,get_eq]
    rfl

theorem result_eq (w : Option (Point d n ℚ)) :
    result d n (w.map List.ofFn) = report (Answer.read (w.getD 0)) := by
  cases w with
  | some v => exact unpack_eq v
  | none =>
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp [result,unpack,report,Answer.read,primal,Function.comp_def]
    · apply Rational.Binary.tabulate_ofMatrix
      intro i j
      simp [Answer.read,dual]

def cost (c : List ℚ) (R ε δ : ℚ) : ℚ :=
  1 + (2 * (R * (c.map fun q => |q|).sum) + ε) / δ

theorem cost_eq (c : Fin d → ℚ) (R ε δ : ℚ) :
    cost (List.ofFn c) R ε δ = penalty c R ε δ := by
  simp [cost,List.map_ofFn,List.sum_ofFn,Function.comp_def,penalty]

def recover (o : Output) (z : List ℚ) (σ : ℚ) :=
  let t := o.2.1
  (List.range z.length).map fun i =>
    σ / (σ+t) * o.1.getD i 0 + t / (σ+t) * z.getD i 0

theorem recover_eq (a : Answer d n) (z : Fin d → ℚ) (σ : ℚ) :
    recover (report a) (List.ofFn z) σ = List.ofFn (repair a.x z σ a.t) := by
  simp [recover,report,List.map_range_eq_ofFn,List.getD_eq_getElem?_getD]
  rfl


attribute [local irreducible] RatTable.enc encRat
variable {α : Type} {e : α ↪ List Bool} {D N : α → ℕ} {V Z : α → List ℚ}
  {T : α → Output} {r s t : α → ℚ}

@[fun_prop] theorem result_polyTime {W : α → Option (List ℚ)}
    (hd : ComputableInPolyTime D e encUnary) (hn : ComputableInPolyTime N e encUnary)
    (hw : ComputableInPolyTime W e (encSilentOption (encList encRat))) :
    ComputableInPolyTime (fun a => result (D a) (N a) (W a)) e encOutput := by
  polytime [result,unpack,JointData.raw,encOutput]

@[fun_prop] theorem cost_polyTime (hv : ComputableInPolyTime V e (encList encRat))
    (hr : ComputableInPolyTime r e encRat) (ht : ComputableInPolyTime t e encRat)
    (hs : ComputableInPolyTime s e encRat) :
    ComputableInPolyTime (fun a => cost (V a) (r a) (t a) (s a)) e encRat := by
  polytime [cost]

@[fun_prop] theorem recover_polyTime (ho : ComputableInPolyTime T e encOutput)
    (hz : ComputableInPolyTime Z e (encList encRat)) (hs : ComputableInPolyTime s e encRat) :
    ComputableInPolyTime (fun a => recover (T a) (Z a) (s a)) e (encList encRat) := by
  polytime [recover]

end MatrixAlgorithms.SDP.Binary
