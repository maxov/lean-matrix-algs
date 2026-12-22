module
public import Algorithms.Machine.Sequence.PathNode
public import Algorithms.Machine.RAM.Registers

/-! Emit the parent table edits for each kind of branch. The
machine uses the same triple representation as the installation loop. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathNode
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup
variable {α : Type} {h b w p : ℕ} {a : Layout α} {s t : Machine}
    {x y z : Tree α h}

def window : Fin 7 ↪ Fin 24 :=
  ⟨fun i => ⟨if i.val = 2 then 18 else i.val,by split <;> omega⟩,by
    intro i j eq
    have v := congrArg (@Fin.val 24) eq
    simp only at v
    apply Fin.ext
    split at v <;> split at v <;> omega⟩

def batch (a : Layout α) (p : ℕ) (us : Log α) (s t : Machine) : Prop :=
  LogAt a (Registers.view window t) p us ∧ t.regs 12 = .inl (p+3*us.length) ∧
  (∀ i, i.val < 12 ∨ 20 ≤ i.val → t.regs i = s.regs i) ∧
  ∀ j, j < p ∨ p+3*us.length ≤ j → t.mem j = s.mem j

structure Built (a : Layout α) (p : ℕ) (s t : Machine) (r : Tree α h) (us : Log α) : Prop where
  root : Child a t r 15 17 16
  zero : t.regs 19 = .inr 0
  log : batch a p us s t

def joinTwo : Code real 24 :=
  .seq two (Record.emit 12 1 [3,15,0,4,15,6])

def joinThree : Code real 24 :=
  .seq three (Record.emit 12 1 [3,15,0,4,15,6,5,15,18])

theorem joinTwo_spec (setup : Setup a p s) (l : Child a s x 3 6 9) (r : Child a s y 4 7 10)
    (room : a.room w b) (wide : b ≤ w) (len : (Tree.two x y).items.length < 2^b)
    (space : p+6 < 2^w) :
    ∃ t, Exec w joinTwo s t 19 ∧ Built a p s t (Tree.two x y) (Guide.pair x y) := by
  obtain ⟨d,run,out⟩ := two_spec setup l r room wide len
  have size := len
  rw [Tree.two_items,List.length_append] at size
  have left := fit room (t := x) (by omega)
  have right := fit room (t := y) (by omega)
  have parent := fit room len
  have count : x.count < 2^w := by
    rw [← x.length]
    exact lt_of_lt_of_le (by omega : x.items.length < 2^b) (Nat.pow_le_pow_right (by decide) wide)
  let v : List (ℕ ⊕ ℝ) :=
    [.inl (a.addr h x.key),.inl (a.addr (h+1) (Tree.two x y).key),.inl 0,
     .inl (a.addr h y.key),.inl (a.addr (h+1) (Tree.two x y).key),.inl x.count]
  have good : Record.Valid w v := by
    unfold entry at left right parent
    simp [v,Record.Valid,admissible,Tree.key,left,right,parent,count]
  obtain ⟨u,e,ptr,cells,regs,frame⟩ := Record.emit_spec [3,15,0,4,15,6]
    ((out.regs 12 (by decide)).trans setup.pos) ((out.regs 1 (by decide)).trans setup.one)
    (by decide) (by decide) space (by
      simp only [List.map_cons,List.map_nil,out.root.ptr,out.regs 3 (by decide),
        out.regs 4 (by decide),out.regs 0 (by decide),out.regs 6 (by decide),
        setup.zero,l.ptr,r.ptr,l.size]; rfl) good
  obtain ⟨i,j,k,m,n,o,_⟩ := cells
  exact ⟨u,run.seq e,⟨⟨(regs 15 (by decide)).trans out.root.ptr,
    (regs 17 (by decide)).trans out.root.size,(regs 16 (by decide)).trans out.root.val⟩,
    (regs 19 (by decide)).trans out.zero,⟨⟨⟨i,j,k⟩,⟨m,n,o⟩,trivial⟩,ptr,
    fun f hf => (regs f (by omega)).trans (out.regs f (by omega)),
    fun j hj => (frame j hj).trans (congrFun out.mem j)⟩⟩⟩

theorem joinThree_spec (setup : Setup a p s) (l : Child a s x 3 6 9) (r : Child a s y 4 7 10)
    (m : Child a s z 5 8 11) (room : a.room w b) (wide : b ≤ w) (len : (Tree.three x y z).items.length < 2^b)
    (space : p+9 < 2^w) :
    ∃ t, Exec w joinThree s t 30 ∧ Built a p s t (Tree.three x y z) (Guide.triple x y z) := by
  obtain ⟨d,run,out,prefixSum⟩ := three_spec setup l r m room wide len
  have size := len
  rw [Tree.three_items,List.length_append,List.length_append] at size
  have left := fit room (t := x) (by omega)
  have right := fit room (t := y) (by omega)
  have last := fit room (t := z) (by omega)
  have parent := fit room len
  have count : x.count < 2^w := by
    rw [← x.length]
    exact lt_of_lt_of_le (by omega : x.items.length < 2^b) (Nat.pow_le_pow_right (by decide) wide)
  have sum : x.count+y.count < 2^w := by
    rw [← x.length,← y.length]
    exact lt_of_lt_of_le (by omega : x.items.length+y.items.length < 2^b) (Nat.pow_le_pow_right (by decide) wide)
  let v : List (ℕ ⊕ ℝ) :=
    [.inl (a.addr h x.key),.inl (a.addr (h+1) (Tree.three x y z).key),.inl 0,
     .inl (a.addr h y.key),.inl (a.addr (h+1) (Tree.three x y z).key),.inl x.count,
     .inl (a.addr h z.key),.inl (a.addr (h+1) (Tree.three x y z).key),.inl (x.count+y.count)]
  have good : Record.Valid w v := by
    unfold entry at left right last parent
    simp [v,Record.Valid,admissible,Tree.key,left,right,last,parent,count,sum]
  obtain ⟨u,e,ptr,cells,regs,frame⟩ := Record.emit_spec [3,15,0,4,15,6,5,15,18]
    ((out.regs 12 (by decide)).trans setup.pos) ((out.regs 1 (by decide)).trans setup.one)
    (by decide) (by decide) space (by
      simp only [List.map_cons,List.map_nil,out.root.ptr,out.regs 3 (by decide),
        out.regs 4 (by decide),out.regs 0 (by decide),out.regs 6 (by decide),
        out.regs 5 (by decide),prefixSum,setup.zero,l.ptr,r.ptr,m.ptr,l.size]; rfl) good
  obtain ⟨i,j,k,f,n,o,q,u₁,u₂,_⟩ := cells
  exact ⟨u,run.seq e,⟨⟨(regs 15 (by decide)).trans out.root.ptr,
    (regs 17 (by decide)).trans out.root.size,(regs 16 (by decide)).trans out.root.val⟩,
    (regs 19 (by decide)).trans out.zero,⟨⟨⟨i,j,k⟩,⟨f,n,o⟩,⟨q,u₁,u₂⟩,trivial⟩,ptr,
    fun f hf => (regs f (by omega)).trans (out.regs f (by omega)),
    fun j hj => (frame j hj).trans (congrFun out.mem j)⟩⟩⟩

end RAMLib.Algebraic.PathNode
