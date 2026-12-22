import Algorithms.Machine.Compilation.Compiler.Scan

/-! Restore both routing tapes in order, including the last blank
test. The output is a suffix-preserving permutation of the two scans. -/
namespace BitComplexity.Wire
noncomputable section

variable {Q : Type} {t : Q → Row Q} {i j k : Q}

theorem rewind (h : t i = drain i j) (d l r : Word) :
    Steps t i ⟨d,l,r⟩ j ⟨r.reverse ++ (l.reverse ++ d),[],[]⟩
      (2*(l.length+r.length+1)) := by
  induction l generalizing d with
  | nil =>
    induction r generalizing d with
    | nil =>
      exact Steps.two (d := .keep) (l := .keep) (r := .keep) (by rw [h]; rfl)
        (.keep _) (.keep _) (.keep _)
    | cons b r ih =>
      have s : Steps t i ⟨d,[],b::r⟩ i ⟨b::d,[],r⟩ 2 :=
        Steps.two (d := .push b) (l := .keep) (r := .pop) (by rw [h]; rfl)
          (.push _ _) (.keep _) (.pop _ _)
      convert s.seq (ih (b::d)) using 1 <;> simp; omega
  | cons b l ih =>
    have s : Steps t i ⟨d,b::l,r⟩ i ⟨b::d,l,r⟩ 2 :=
      Steps.two (d := .push b) (l := .pop) (r := .keep) (by rw [h]; rfl)
        (.push _ _) (.pop _ _) (.keep _)
    convert s.seq (ih (b::d)) using 1 <;> simp; omega

def emit : Op → Fragment
  | .skip => .empty
  | .push b => .single (fun _ k _ => edits k (.push b) .keep .keep)
  | .branch x y => .branch (emit x) (emit y)
  | .loop p => .loop .discard (emit p)
  | .seq p q => .seq (emit p) (emit q)
  | .drop x => .seq (scanner .discard x) (.single drain)
  | .dup x => .seq (scanner .both x) (.single drain)
  | .swap x y => .seq (.seq (scanner .left x) (scanner .right y)) (.single drain)

end
end BitComplexity.Wire
