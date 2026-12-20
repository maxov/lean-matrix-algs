import MatrixAlgorithms.Banked.Richardson
import MatrixAlgorithms.Banked.Shared

namespace RealRAM
noncomputable section

/-- Only calls explicitly linked at these sites count. The proof makes no
claim about the internal call structure of a replacement operator. -/
inductive Site where | A | B | localWork
  deriving DecidableEq, Repr

structure Event where
  site : Site
  code : Program

inductive Schedule where
  | last (e : Event)
  | thenDo (e : Event) (tail : Schedule)

namespace Schedule

def erase : Schedule → Program
  | .last e => e.code
  | .thenDo e q => e.code ;; q.erase

def trace : Schedule → List Site
  | .last e => [e.site]
  | .thenDo e q => e.site :: q.trace

def observe (s : Memory) : Schedule → Result Memory × List Site
  | .last e => (run e.code emptyEnv s,[e.site])
  | .thenDo e q =>
    let a := run e.code emptyEnv s
    let b := q.observe a.value
    (⟨b.1.value,a.usage.append b.1.usage⟩,e.site::b.2)

theorem observe_eq (p : Schedule) (s : Memory) :
    p.observe s = (run p.erase emptyEnv s,p.trace) := by
  induction p generalizing s with
  | last => rfl
  | thenDo e q ih => simp only [observe,ih,erase,trace,run]

def repeatTrace (p : Schedule) (s : Memory) : ℕ → Result Memory × List Site
  | 0 => (⟨s,0,0⟩,[])
  | i+1 =>
    let a := p.repeatTrace s i
    let b := p.observe a.1.value
    (⟨b.1.value,a.1.usage.append (b.1.usage.append ⟨2,i+1⟩)⟩,a.2 ++ b.2)

def measured (p : Schedule) (n : NatExpr 0) (s : Memory) :=
  let bound := n.eval emptyEnv s
  let a := p.repeatTrace s bound.value
  (Result.mk a.1.value ((bound.usage.append ⟨1,0⟩).append a.1.usage),a.2)

theorem measured_eq (p : Schedule) (n : NatExpr 0) (s : Memory) :
    (p.measured n s).1 = run (.times n p.erase) emptyEnv s ∧
    ∀ site, (p.measured n s).2.count site = n.read emptyEnv s * p.trace.count site := by
  have aux (k : ℕ) :
      (p.repeatTrace s k).1 = iterations (fun _ => run p.erase emptyEnv) s k ∧
      ∀ site, (p.repeatTrace s k).2.count site = k * p.trace.count site := by
    induction k with
    | zero => simp [repeatTrace,iterations]
    | succ k ih =>
      simp only [repeatTrace,observe_eq,ih.1,iterations,List.count_append,ih.2,Nat.succ_mul]
      exact ⟨trivial,fun _ => trivial⟩
  refine ⟨?_,(aux _).2⟩
  dsimp only [measured]
  rw [(aux _).1]
  rfl

end Schedule

variable {F G : Family}
namespace Richardson
def schedule (S : System F G) (p : Placement) : Schedule :=
  .thenDo ⟨.A,S.A.code 1 (p.bank .image)⟩ <|
  .thenDo ⟨.localWork,Body.minus.zip 2 (p.bank .image) 6 (p.bank .residual)⟩ <|
  .thenDo ⟨.B,S.B.code (p.bank .residual) (p.bank .correction)⟩ <|
  .last ⟨.localWork,Body.axpy.zip 1 (p.bank .correction) 6 1⟩

theorem counts (S : System F G) (p : Placement) (z : Input F G) (s : Memory)
    (h : (inputs S).holds z s) :
    let tr := (schedule S p).measured (.load 0 (.lit 3)) s
    tr.1 = run (constructAt S p).impl.program emptyEnv s ∧
      tr.2.count .A = z.k ∧ tr.2.count .B = z.k := by
  obtain ⟨e,c⟩ := (schedule S p).measured_eq (.load 0 (.lit 3)) s
  refine ⟨e,?_,?_⟩
  · exact (c .A).trans ((Nat.mul_one _).trans h.1.count)
  · exact (c .B).trans ((Nat.mul_one _).trans h.1.count)
end Richardson

namespace Shared
def schedule (A : Operator F 0) (p : Placement) : Schedule :=
  .thenDo ⟨.A,A.code 1 p.u⟩ <| .thenDo ⟨.localWork,inner p.u p.u 4 false⟩ <|
    .last ⟨.localWork,VectorAdd.placed p.u 2 3⟩

theorem once (A : Operator F 0) (p : Placement) (s : Memory) :
    ((schedule A p).observe s).1 = run (plan A p).impl.program emptyEnv s ∧
    ((schedule A p).observe s).2.count .A = 1 := by
  rw [Schedule.observe_eq]
  exact ⟨rfl,rfl⟩

end Shared
end
end RealRAM
