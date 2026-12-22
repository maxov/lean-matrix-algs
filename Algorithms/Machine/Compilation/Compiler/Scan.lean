import Algorithms.Machine.Compilation.Compiler.Steps

/-! The controller consumes one prefix code, with one transition
pair per bit. A many node has one tag test shared by all iterations. -/
namespace BitComplexity.Wire
noncomputable section

variable {Q : Type} {t : Q → Row Q} {i j k : Q}

def scanner (m : Route) : Shape → Fragment
  | .unit => .empty
  | .bit => .single (fun _ k => send m k k)
  | .seq x y => .seq (scanner m x) (scanner m y)
  | .many x => .loop m (scanner m x)

theorem scan {m : Route} {x : Shape} {w : Word} (h : Reads x w)
    (code : Linked t (scanner m x) i j) (d l r : Word) :
    Steps t i ⟨w++d,l,r⟩ j (route m w ⟨d,l,r⟩) (2*w.length) := by
  induction h generalizing i j d l r with
  | unit =>
    rw [Linked.empty code]
    simpa [route] using (Steps.refl (t := t) (i := j) (s := ⟨d,l,r⟩))
  | bit b =>
    simpa using Steps.route_bit (m := m) (yes := j) (no := j) code.single b d l r
  | nil =>
    obtain ⟨k,row,_⟩ := Linked.loop code
    exact Steps.route_bit row false d l r
  | @seq x y u v _ _ f g =>
    obtain ⟨k,a,b⟩ := Linked.seq code
    rw [List.append_assoc,List.length_append,Nat.mul_add,route_append]
    exact (f a (v++d) l r).seq (g b d _ _)
  | @cons x a b _ _ f g =>
    obtain ⟨k,row,body⟩ := Linked.loop code
    change Steps _ _ (([true] ++ (a ++ b)) ++ d |> fun w => Stacks.mk w l r)
      _ (route m ([true] ++ (a ++ b)) _) _
    rw [List.append_assoc,List.append_assoc,route_append,route_append]
    simp only [List.singleton_append,List.length_cons,List.length_append,add_comm _ 1,Nat.mul_add]
    exact (Steps.route_bit row true _ l r).seq ((f body (b++d) _ _).seq (g code d _ _))

end
end BitComplexity.Wire
