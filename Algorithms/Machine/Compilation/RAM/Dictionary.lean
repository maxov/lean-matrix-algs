import Algorithms.Machine.Compilation.RAM.TestCode

/-! Registers and memory are finite association lists. The first
matching key wins, including after a write. A miss is the word zero. -/
namespace BitComplexity.Wire.RAM
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

open Cell

variable {r w : ℕ}

abbrev Table := List (ℕ × Cell)
abbrev Store := Table × Table

def read (l : Table) (k : ℕ) : Cell :=
  (l.lookup k).getD (word 0)

theorem read_shadow (l : Table) (i : ℕ) (x y : Cell) :
    read ((i,x)::(i,y)::l) i = x := by simp [read]

theorem val_read_nil (i : ℕ) : val (read [] i) = .inl 0 := rfl

def decode (s : Store) : Data M r :=
  ⟨fun i => val (read s.1 i.val),fun i => val (read s.2 i)⟩

def set (s : Store) (i : ℕ) (v : Cell) : Store := ((i,v)::s.1,s.2)
def write (s : Store) (i : ℕ) (v : Cell) : Store := (s.1,(i,v)::s.2)

theorem decode_set (s : Store) (i : Fin r) (v : Cell) :
    decode (set s i.val v) = (decode s).set i (val v) := by
  refine Data.ext ?_ rfl
  funext j
  by_cases eq : j = i
  · subst j; simp [decode,set,Data.set,read]
  have ne : j.val ≠ i.val := fun h => eq (Fin.ext h)
  simp [decode,set,Data.set,eq,read,List.lookup_cons,beq_eq_false_iff_ne.mpr ne]

theorem decode_write (s : Store) (i : ℕ) (v : Cell) :
    decode (r := r) (write s i v) = (decode s).write i (val v) := by
  refine Data.ext rfl ?_
  funext j
  by_cases eq : j = i
  · subst j; simp [decode,write,Data.write,read]
  simp [decode,write,Data.write,eq,read,List.lookup_cons,beq_eq_false_iff_ne.mpr eq]

open Proc

def reverse (X : Type) [Format X] : Proc (@List.reverse X) :=
  (((self (List X)).pair (const _ ([] : List X))).thenDo (cons X).fold).change (by
    intro l
    have g (l v : List X) : l.foldl (fun a b => b::a) v = l.reverse ++ v := by
      induction l generalizing v <;> simp [*]
    exact (g l []).trans (List.append_nil _))

def chooseEntry : Proc (fun z : (ℕ × Cell) × ℕ × Cell =>
    (z.2.1, if z.2.1 = z.1.1 then z.1.2 else z.2.2)) :=
  let l := fst (ℕ × Cell) (ℕ × Cell)
  let r := snd (ℕ × Cell) (ℕ × Cell)
  let key := r.thenDo (fst _ _)
  (key.pair ((key.eq (l.thenDo (fst _ _))).cond
    (l.thenDo (snd _ _)) (r.thenDo (snd _ _)))).change (by intro; simp)

def fetch : Proc (fun a : ℕ × Table => read a.2 a.1) :=
  ((((snd ℕ Table).thenDo (reverse _)).pair ((fst _ _).pair (const _ (word 0)))).thenDo
    (chooseEntry.fold.thenDo (snd _ _))).change (by
      rintro ⟨k,l⟩
      suffices l.reverse.foldl (fun (t : ℕ × Cell) (a : ℕ × Cell) =>
          (t.1,if t.1 = a.1 then a.2 else t.2)) (k,word 0) = (k,read l k) from
        congrArg Prod.snd this
      induction l with
      | nil => rfl
      | cons a l ih =>
        obtain ⟨i,v⟩ := a
        rw [List.reverse_cons,List.foldl_append,ih]
        by_cases eq : k = i
        · simp [read,eq]
        simp [read,List.lookup_cons,eq,beq_eq_false_iff_ne.mpr eq])

end
end BitComplexity.Wire.RAM
