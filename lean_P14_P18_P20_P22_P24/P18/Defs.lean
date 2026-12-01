/-
The regular 18-gon norm on the plane `ℂ ≅ ℝ²` and its unit-distance graph.
-/
import Mathlib

open Complex

namespace P18

noncomputable section

/-- `θ = π / 9`. -/
def θ : ℝ := Real.pi / 9

/-- `ζ = exp(iπ/9)`; the polygon is `P₁₈ = conv {ζ^k : k < 18}`. -/
def ζ : ℂ := Complex.exp (θ * I)

/-- Support functional of side `k` (the side from `ζ^k` to `ζ^(k+1)`), up to the factor `h`:
`L_k(z) = Re(z conj ζ^k) + Re(z conj ζ^(k+1))`. -/
def Lside (k : ℕ) (z : ℂ) : ℝ :=
  (z * (starRingEnd ℂ) (ζ ^ k)).re + (z * (starRingEnd ℂ) (ζ ^ (k + 1))).re

/-- Value of every `L_k` on its own side: `h = 1 + cos(π/9)`. -/
def hside : ℝ := 1 + Real.cos θ

/-- The P₁₈-norm: `‖z‖ = max_k L_k(z) / h`. -/
def p18norm (z : ℂ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 18 => Lside k z)) / hside

end

end P18
