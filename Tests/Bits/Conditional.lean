import Algorithms.Machine.Compilation.RAM.Conditional

namespace BitComplexity.Wire.RAM
open Cell
noncomputable section

example (l : Table) (i : ℕ) (x y : Cell) :
    read ((i,x)::(i,y)::l) i = x := read_shadow l i x y

example (i : ℕ) : val (read [] i) = .inl 0 := val_read_nil i

end
end BitComplexity.Wire.RAM
