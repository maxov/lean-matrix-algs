import GraphAlgorithms.Banked.IncidenceWork

/-! The input predicate is inhabited for every finite ticket supply.
This encoder describes initial memory. None of its cells beyond the
ordinary graph, headers, two vectors and random inputs are required. -/
namespace GraphAlgorithms.Elim.Incidence
open RealRAM
noncomputable section
variable {n m M : ℕ}

def flatten (i : Fin n × Fin M) := addr i.1 i.2

theorem injective : Function.Injective (flatten (n := n) (M := M)) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  obtain ⟨rfl,eq⟩ := addr_unique x y i j h
  rw [Fin.ext eq]

def interleave (w : Fin n → Fin M → Ticket) :=
  Function.extend flatten (fun i => (w i.1 i.2).val) (fun _ => 0)

theorem interleave_at (w : Fin n → Fin M → Ticket) (i : Fin n) (j : Fin M) :
    interleave w (addr i j) = (w i j).val :=
  injective.extend_apply (fun p => (w p.1 p.2).val) (fun _ => 0) (i,j)

def encode (G : Graph n m) (d b : Vec n) (p r : ℕ) (w : Supply (n+1) ((m+n)*r)) : Memory :=
  ⟨fun bank =>
    if bank = 0 then fun j => if j = 0 then n else if j = 1 then m else if j = 2 then p else r
    else if bank = 1 then pad (fun i => (G.src i).val) else pad (fun i => (G.dst i).val),
   fun bank =>
    if bank = 0 then pad G.weight else if bank = 4 then pad d else if bank = 5 then pad b
    else if bank = 24 then pad (fun i => (w.pick i).val) else if bank = 25 then interleave w.u
    else interleave w.v⟩

theorem encode_spec (G : Graph n m) (d b : Vec n) (p r : ℕ) (w : Supply (n+1) ((m+n)*r)) :
    Source G d b p r w (encode G d b p r w) :=
  ⟨⟨⟨rfl,rfl,pad_val (fun i => (G.src i).val),pad_val (fun i => (G.dst i).val),pad_val G.weight⟩,
    pad_val d,pad_val b⟩,rfl,rfl,pad_val (fun i => (w.pick i).val),
    interleave_at w.u,interleave_at w.v⟩

theorem outcome_path {r : ℕ} (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i) (hr : 0 < r)
    (w : Supply (n+1) ((m+n)*r)) :
    Path (Elim.active n) (Elim.setup G d pos r hr) (outcome G d pos hr w) :=
  (builder_spec pos hr (encode_spec G d 0 0 r w)).1

end
end GraphAlgorithms.Elim.Incidence
