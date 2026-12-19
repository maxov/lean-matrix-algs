import RealRAM.Frames

/-! A computable test for the syntactic frame, including both branch arms.
Large composed commands need no list of definitions to unfold at each use. -/
namespace RealRAM.Code
variable {ext : Bool} {d : ℕ}

def touches (b : Bank) : {d : ℕ} → Code ext d → Bool
  | _, .skip => false
  | _, .store a _ _ => decide (b = .scalar a)
  | _, .storeNat a _ _ => decide (b = .nat a)
  | _, .seq p q | _, .branch _ p q => p.touches b || q.touches b
  | _, .forRange _ p | _, .guardedLoop _ _ p | _, .block p => p.touches b

theorem untouched {p : Code ext d} {b : Bank} : p.touches b = false ↔ ¬ p.writes b := by
  induction p <;> simp_all [touches,writes,scalarBank,Region.union]

end RealRAM.Code
