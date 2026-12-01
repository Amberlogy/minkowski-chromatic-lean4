/-
The main theorem restated with the Minkowski functional of `P₁₈ = conv {ζ^k : k < 18}`.
-/
import P18.Main
import P18.Gauge

open Complex

namespace P18

theorem ζ_eq : ζ = RegPoly.ζ 9 := by
  simp only [ζ, RegPoly.ζ, θ, RegPoly.θ]; norm_num

theorem p18norm_eq_pnorm (z : ℂ) : p18norm z = RegPoly.pnorm 9 z := by
  have hL : ∀ k : ℕ, Lside k z = RegPoly.L 9 k z := fun k => by
    simp only [Lside, RegPoly.L, ζ_eq]
  have hh : hside = RegPoly.h 9 := by
    simp only [hside, RegPoly.h, θ, RegPoly.θ]; norm_num
  simp only [p18norm, RegPoly.pnorm, hL, hh]

/-- `p18norm` is the Minkowski functional of the regular 18-gon. -/
theorem p18norm_eq_gauge (z : ℂ) : p18norm z = gauge (RegPoly.P 9) z := by
  rw [p18norm_eq_pnorm, RegPoly.gauge_eq]

/-- The unit-distance graph of the plane for the norm whose unit ball is `P₁₈`. -/
noncomputable def gaugeGraph : SimpleGraph ℂ where
  Adj x y := x ≠ y ∧ gauge (RegPoly.P 9) (x - y) = 1
  symm := ⟨fun x y h => ⟨h.1.symm, by
    rw [← p18norm_eq_gauge, ← neg_sub, p18norm_neg, p18norm_eq_gauge]; exact h.2⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

theorem gaugeGraph_eq : gaugeGraph = unitGraph := by
  ext x y; simp only [gaugeGraph, unitGraph, p18norm_eq_gauge]

/-- **Main theorem, gauge form.** -/
theorem chi_P18_ge_five_gauge (hunsat : ¬ Sat g9cnf) : 5 ≤ gaugeGraph.chromaticNumber := by
  rw [gaugeGraph_eq]; exact chi_P18_ge_five hunsat

end P18
