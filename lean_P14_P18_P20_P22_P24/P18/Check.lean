/-
Kernel-checked computations on the data (plain `decide +kernel`, no `native_decide`).
-/
import P18.Basic

namespace P18

theorem pw_eq : Data.pw = 2 ^ Data.prec := by decide +kernel

theorem edgeB_ok : edgeB Data.pts Data.edges = true := by decide +kernel

theorem edges_lt : Data.edges.all (fun e => e.1 < nv && e.2 < nv) = true := by decide +kernel

theorem tri_edges :
    ((525, 582) ∈ Data.edges ∧ (525, 610) ∈ Data.edges ∧ (582, 610) ∈ Data.edges) := by
  decide +kernel

end P18
