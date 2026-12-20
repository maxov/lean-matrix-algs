import MatrixAlgorithms.Sparse
import MatrixAlgorithms.Banked.Vector

namespace MatrixAlgorithms.COO
open RealRAM Matrix Finset
noncomputable section
variable {m n z : ℕ} (A : COO m n z)

/-- Row and column banks are explicit so a transpose view is a pair
of swapped bank names. Header cells are also named independently. -/
structure Stored (rows cols r c w : BankId) (s : Memory) : Prop where
  height : s.nat 0 rows = m
  width : s.nat 0 cols = n
  entries : s.nat 0 2 = z
  row : ∀ i : Fin z, s.nat r i = (A.row i).val
  col : ∀ i : Fin z, s.nat c i = (A.col i).val
  value : Holds w A.value s

variable {A} {rows cols r c w a out : BankId} {s : Memory}

theorem transpose_view :
    Hoare (ext := true) .skip (A.Stored rows cols r c w) (A.swap.Stored cols rows c r w) 0 :=
  fun _ h => ⟨⟨h.width, h.height, h.entries, h.col, h.row, h.value⟩, le_rfl⟩

def mul (rows r c w a out : BankId) (ext : Bool := true) : Code ext 0 :=
  zeros (.load 0 (.lit rows)) out ;;
  scatter (.load 0 (.lit 2)) out (.load r (.index 0)) (.mul (.load w (.index 0)) (.load a (.load c (.index 0))))

theorem mul_spec (h : A.Stored rows cols r c w s) {x : Vec n} (hx : Holds a x s)
    (hw : w ≠ out) (ha : a ≠ out) (ext : Bool := true) :
    Hoare (mul rows r c w a out ext) (· = s) (fun t => ScalarFrame out s t ∧ Holds out (A.matrix *ᵥ x) t)
      ((3 + m * 5) + (3 + z * 15)) := by
  apply (zeros_spec (ext := ext) s (.load 0 (.lit rows)) out h.height).bind
  rintro u ⟨f, hz⟩
  apply (scatter_spec (ext := ext) emptyEnv u (.load 0 (.lit 2)) out (.load r (.index 0)) (.mul (.load w (.index 0)) (.load a (.load c (.index 0))))
    A.row (fun i => A.value i * x (A.col i)) 0
    (show u.nat 0 2 = z by rw [f.nat, h.entries]) hz ?_).post
  · rintro t ⟨g, v⟩
    refine ⟨f.trans g, fun i => ?_⟩
    rw [v i, mul_apply]
    simp
  intro i t g
  have ft := f.trans g
  change t.nat r i = _ ∧ t.scalar w i * t.scalar a (t.nat c i) = _
  rw [ft.nat, h.row i, h.col i, ft.keep hw h.value i, ft.keep ha hx (A.col i)]
  exact ⟨rfl, rfl⟩

end
end MatrixAlgorithms.COO

namespace RealRAM
open Matrix Finset
noncomputable section

export MatrixAlgorithms (COO)
namespace COO
export MatrixAlgorithms.COO (mk row col value matrix mul_apply swap matrix_swap
  Stored transpose_view mul mul_spec)
end COO

theorem diagonal_spec {n : ℕ} (s : Memory) (a b out : BankId) (d x : Vec n)
    (hn : s.nat 0 0 = n) (hd : Holds a d s) (hx : Holds b x s) :
    Hoare (zipVec .mul a b out) (· = s)
      (fun t => ScalarFrame out s t ∧ Holds out (diagonal d *ᵥ x) t) (3 + n * 10) := by
  apply (zip_spec s .mul a b out d x hn hd hx).post
  rintro t ⟨f, ht⟩
  exact ⟨f, fun i => by rw [mulVec_diagonal]; exact ht i⟩

end
end RealRAM
