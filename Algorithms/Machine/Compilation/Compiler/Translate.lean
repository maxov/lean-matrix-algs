import Algorithms.Machine.Compilation.Compiler.Rewind

/-! The log bounds the exact machine execution between the entry
and exit labels. All scratch tapes are empty at both labels. -/
namespace BitComplexity.Wire
noncomputable section

variable {Q : Type} {t : Q → Row Q} {i j k : Q}

theorem simulate {p d e l} (h : Run p d e l) (code : Linked t (emit p) i j) :
    ∃ n ≤ ticks l, Steps t i ⟨d,[],[]⟩ j ⟨e,[],[]⟩ n := by
  induction h generalizing i j with
  | skip =>
    rw [Linked.empty code]
    exact ⟨_,le_rfl,.refl⟩
  | push b d =>
    exact ⟨_,le_rfl,Steps.two (d := .push b) (l := .keep) (r := .keep)
      (by rw [Linked.single code]) (.push _ _) (.keep _) (.keep _)⟩
  | seq _ _ a b =>
    obtain ⟨k,h₁,h₂⟩ := Linked.seq code
    obtain ⟨m,hm,u⟩ := a h₁
    obtain ⟨n,hn,v⟩ := b h₂
    exact ⟨_,by simpa [ticks] using Nat.add_le_add hm hn,u.seq v⟩
  | @branch p q b d e l _ a =>
    obtain ⟨x,y,row,u,v⟩ := Linked.branch code
    have cg : Linked t (emit (if b then p else q)) (if b then x else y) j := by
      cases b <;> assumption
    obtain ⟨n,le,run⟩ := a cg
    have r := Steps.route_bit row b d [] []
    simp [route] at r
    exact ⟨_,by simpa [ticks,add_comm] using Nat.add_le_add_left le 2,r.seq run⟩
  | @stop p d =>
    obtain ⟨k,row,_⟩ := Linked.loop code
    exact ⟨_,le_rfl,by simpa [route,ticks] using Steps.route_bit row false d [] []⟩
  | @loop p d e f l r _ _ a b =>
    obtain ⟨k,row,body⟩ := Linked.loop code
    obtain ⟨m,hm,u⟩ := a body
    obtain ⟨n,hn,v⟩ := b code
    have first := Steps.route_bit row true d [] []
    simp [route] at first
    exact ⟨_,by simpa [ticks,add_assoc,add_comm,add_left_comm] using
      Nat.add_le_add_left (Nat.add_le_add hm hn) 2,first.seq (u.seq v)⟩
  | @drop x w d h =>
    obtain ⟨k,u,v⟩ := Linked.seq code
    have f := scan h u d [] []
    simp [route] at f
    exact ⟨_,by simp [ticks]; omega,f.seq (rewind v.single d [] [])⟩
  | @dup x w d h =>
    obtain ⟨k,u,v⟩ := Linked.seq code
    have f := scan h u d [] []
    simp [route] at f
    have g := f.seq (rewind v.single d w.reverse w.reverse)
    simp [List.reverse_reverse] at g
    exact ⟨_,by simp [ticks]; omega,g⟩
  | @swap x y u v d a b =>
    obtain ⟨k,uv,c⟩ := Linked.seq code
    obtain ⟨k',l,r⟩ := Linked.seq uv
    have f := scan a l (v++d) [] []
    have g := scan b r d u.reverse []
    simp [route] at f g
    have h := (f.seq g).seq (rewind c.single d u.reverse v.reverse)
    simp at h
    exact ⟨_,by simp [ticks]; omega,h⟩

end
end BitComplexity.Wire
