import RealRAM.SparseFactor

/-! In-place application of an elimination list, its diagonal and its
transpose. Only the residual in real bank 7 changes. -/
namespace RealRAM.SparseFactor
noncomputable section
variable {n : ℕ} {s t : Mem} {F : Factor n}

/-- Both passes share one copy of the factor. -/
structure Stored (F : Factor n) (s : Mem) : Prop where
  count : s.nat 0 3 = F.ops.length
  dst : ∀ i (hi : i < F.ops.length), s.nat 3 i = F.ops[i].dst.val
  src : ∀ i (hi : i < F.ops.length), s.nat 4 i = F.ops[i].src.val
  weight : ∀ i (hi : i < F.ops.length), s.real 3 i = F.ops[i].weight
  pivot : Holds 1 F.pivot s

theorem Stored.keep {a : Bank} (h : Stored F s) (f : Frame a s t)
    (h₁ : 1 ≠ a) (h₃ : 3 ≠ a) : Stored F t :=
  ⟨by rw [f.nat, h.count], fun i hi => by rw [f.nat, h.dst i hi],
    fun i hi => by rw [f.nat, h.src i hi],
    fun i hi => by rw [f.real 3 h₃, h.weight i hi], f.keep h₁ h.pivot⟩

def edit (a b : Bank) (k : Addr) := Cmd.store 7 (.load a k)
  (.add (.load 7 (.load a k)) (.mul (.load 3 k) (.load 7 (.load b k))))

def pass (a b : Bank) (k : Addr) := Cmd.loop (header 3) (edit a b k)
def passTime (q : ℕ) (k : Addr) := 3 + q * ((k.cost + 1 +
    (k.cost + 2 + (k.cost + 1 + (k.cost + 2) + 1) + 1) + 1) + 2)

private theorem pass_spec (ops : List (Edit n)) (x : Vec n) (a b : Bank) (k : Addr)
    (count : s.nat 0 3 = ops.length) (hx : Holds 7 x s)
    (lookup : ∀ i (hi : i < ops.length) t, Frame 7 s t →
      t.nat a (k.eval [i] t) = ops[i].dst.val ∧
      t.nat b (k.eval [i] t) = ops[i].src.val ∧ t.real 3 (k.eval [i] t) = ops[i].weight) :
    Triple (pass a b k) (· = s) (fun u => Frame 7 s u ∧ Holds 7 (run ops x) u)
      (passTime ops.length k) := by
  let I := fun i u => Frame 7 s u ∧ Holds 7 (run (ops.take i) x) u
  suffices h : Triple (pass a b k) (· = s) (I ops.length) (passTime ops.length k) by
    simpa [I] using h
  unfold passTime
  apply Triple.loop_const (header 3) ops.length I
  · rintro t rfl
    exact ⟨count, Frame.refl _ _, by simpa [run] using hx⟩
  intro i hi t ht
  obtain ⟨f,y⟩ := ht
  obtain ⟨hd,hs,hw⟩ := lookup i hi t f
  refine ⟨?_,le_rfl⟩
  let e := ops[i]
  let v := run (ops.take i) x
  have eq : ((edit a b k).run [i] t).1 =
      t.write 7 e.dst (v e.dst + e.weight * v e.src) := by
    simp only [edit, Cmd.run, Addr.eval, Expr.eval, hd, hs, hw]
    rw [y ops[i].dst, y ops[i].src]
  rw [eq]
  refine ⟨f.write _ _, ?_⟩
  rw [List.take_succ_eq_append_getElem hi]
  intro j
  rw [read_write]
  simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change (if j.val = e.dst.val then _ else _) = e.apply v j
  rw [y j]
  by_cases h : j = e.dst
  · subst j
    simp [Edit.apply, v, run]
  · simp [Fin.val_inj, h, Edit.apply, v, run]

def reverseIdx := Addr.sub (.sub (header 3) (.lit 1)) idx

theorem forward_spec (h : Stored F s) {x : Vec n} (hx : Holds 7 x s) :
    Triple (pass 3 4 idx) (· = s) (fun t => Frame 7 s t ∧ Holds 7 (run F.ops x) t)
      (3 + F.ops.length * 15) := by
  apply pass_spec F.ops x 3 4 idx h.count hx
  intro i hi t f
  change t.nat 3 i = _ ∧ t.nat 4 i = _ ∧ t.real 3 i = _
  rw [f.nat, f.real 3 (by decide), h.dst i hi, h.src i hi, h.weight i hi]
  exact ⟨rfl,rfl,rfl⟩

theorem backward_spec (h : Stored F s) {x : Vec n} (hx : Holds 7 x s) :
    Triple (pass 4 3 reverseIdx) (· = s)
      (fun t => Frame 7 s t ∧ Holds 7 (run (transposed F.ops) x) t)
      (3 + F.ops.length * 35) := by
  have len : (transposed F.ops).length = F.ops.length := by simp [transposed]
  rw [← len]
  apply pass_spec (transposed F.ops) x 4 3 reverseIdx (h.count.trans len.symm) hx
  intro i hi t f
  have lt := Nat.sub_one_sub_lt_of_lt (show i < F.ops.length by rwa [← len])
  simp only [reverseIdx, header, idx, Addr.eval, List.getElem?_cons_zero, Option.getD_some,
    f.nat, f.real 3 (by decide), h.count, h.src _ lt, h.dst _ lt, h.weight _ lt,
    transposed, List.getElem_map, List.getElem_reverse, Edit.swap, and_self]

def correction := pass 3 4 idx ;; zipVec .div 7 1 7 ;; pass 4 3 reverseIdx

def correctionTime (n q : ℕ) := (3 + q*15) + ((3 + n*10) + (3 + q*35))

theorem correction_spec (h : Stored F s) (hn : s.nat 0 0 = n) {r : Vec n} (hr : Holds 7 r s) :
    Triple correction (· = s) (fun t => Frame 7 s t ∧ Holds 7 (correct F r) t)
      (correctionTime n F.ops.length) := by
  apply (forward_spec h hr).bind
  rintro t ⟨f,y⟩
  have ht := h.keep f (by decide) (by decide)
  apply (zip_spec t .div 7 1 7 _ _ (by rw [f.nat, hn]) y ht.pivot).bind
  rintro u ⟨g,z⟩
  apply (backward_spec (ht.keep g (by decide) (by decide)) z).post
  exact fun _ out => ⟨(f.trans g).trans out.1, out.2⟩

end
end RealRAM.SparseFactor
