import Algorithms.Graph.DynamicForest.Theory.Zeros

/-! Operations on an indexed forest, including a transition to a new
parent relation. Track credits across operations even when the next
operation depends on the last answer. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest
open Finset Relation Classical
variable {V : Type} {p : V → V → Prop} {s t u v x y : V}
  {D L : V → V → Prop} {xs ys zs : List V}

open RAMLib.Sequence
variable {a : Index V} {f : V → ℝ} {w : ℕ} [Fintype V]

def Index.view (a : Index V) (w n : ℕ) (s : V) :=
  expose a.up w n a.paths s

def Index.prefer (a : Index V) (e : Exposure V) : Index V :=
  ⟨a.up,e.store⟩

def Index.change (a : Index V) (w n : ℕ) (e : Event V) : Index V × ℕ :=
  let exposed := a.view w n e.focus
  (⟨e.update a.up,exposed.store⟩,exposed.splices)

theorem Index.Valid.view (ok : a.Valid p D f) (h : Rooted p)
    (size : Fintype.card V < 2^w) (s : V) :
    let e := a.view w (Fintype.card V) s
    (a.prefer e).Valid p (access p D s) f ∧ Bottleneck p s f (edgeMin e) ∧
    e.splices + potential p (access p D s) ≤ potential p D + (1+2*w) := by
  have spec := expose_spec h ok.pref ok.paths size ok.parent s
  refine ⟨⟨ok.parent,spec.covers,ok.pref.expose h s⟩,spec.edgeMin h ok.pref size,?_⟩
  have work := spec.work
  have pay := ok.pref.amortized h s size
  change (expose a.up w (Fintype.card V) a.paths s).splices + _ ≤ _
  omega

theorem Index.Valid.change (ok : a.Valid p D f) {e : Event V} (legal : Legal p [e])
    (size : Fintype.card V < 2^w)
    (fee : potential (e.next p) (access p D e.focus) ≤ potential p (access p D e.focus) + w) :
    let z := a.change w (Fintype.card V) e
    z.1.Valid (e.next p) (access p D e.focus) f ∧
    z.2 + potential (e.next p) (access p D e.focus) ≤ potential p D + (1+3*w) := by
  obtain ⟨v,_,cost⟩ := ok.view legal.rooted size e.focus
  obtain ⟨up,pref⟩ := legal.update ok
  refine ⟨⟨up,v.paths,pref⟩,?_⟩
  change (a.view w (Fintype.card V) e.focus).splices + _ ≤ _
  omega

variable {q : V → V → Prop}

theorem Index.Valid.cut (ok : a.Valid p D f) (edge : Splice q p u v)
    (size : Fintype.card V < 2^w) :
    let z := a.change w (Fintype.card V) (.cut u v)
    z.1.Valid q (access p D v) f ∧
    z.2 + potential q (access p D v) ≤ potential p D + (1+3*w) := by
  have ans := ok.change (e := .cut u v) (.cut edge (.done edge.before)) size
    (by rw [edge.cut_eq]; exact edge.cut_budget D size)
  rw [edge.cut_eq] at ans
  exact ans

theorem Index.Valid.link (ok : a.Valid p D f) (edge : Splice p q u v)
    (size : Fintype.card V < 2^w) :
    let z := a.change w (Fintype.card V) (.link u v)
    z.1.Valid q (access p D v) f ∧
    z.2 + potential q (access p D v) ≤ potential p D + (1+3*w) := by
  have ans := ok.change (e := .link u v) (.link edge (.done edge.after)) size
    (by rw [edge.link_eq]; exact edge.link_budget D size)
  rw [edge.link_eq] at ans
  exact ans

end GraphAlgorithms.DynamicForest
