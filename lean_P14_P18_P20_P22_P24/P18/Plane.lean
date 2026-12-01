/-
Part A: the unit-distance graph of (ℂ, P₁₈-norm) and the finite-subgraph bridge.
-/
import P18.Geometry

open Complex

namespace P18

noncomputable section

theorem ζ_pow_nine : ζ ^ 9 = -1 := by
  rw [ζ_pow, show (((9 : ℕ) : ℝ) * θ : ℝ) = Real.pi by unfold θ; push_cast; ring,
    Complex.exp_pi_mul_I]

theorem ζ_pow_eighteen : ζ ^ 18 = 1 := by
  rw [show 18 = 9 * 2 by rfl, pow_mul, ζ_pow_nine]; norm_num

theorem ζ_pow_mod (n : ℕ) : ζ ^ (n % 18) = ζ ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 18, pow_add, pow_mul, ζ_pow_eighteen, one_pow, mul_one]

theorem Lside_neg (k : ℕ) (z : ℂ) : Lside k (-z) = -Lside k z := by
  simp only [Lside, neg_mul, Complex.neg_re]; ring

theorem Lside_shift (k : ℕ) (z : ℂ) : Lside ((k + 9) % 18) z = -Lside k z := by
  have h1 : ζ ^ ((k + 9) % 18) = -ζ ^ k := by rw [ζ_pow_mod, pow_add, ζ_pow_nine]; ring
  have h2 : ζ ^ ((k + 9) % 18 + 1) = -ζ ^ (k + 1) := by
    rw [pow_succ, h1, pow_succ]; ring
  simp only [Lside, h1, h2, map_neg, mul_neg, Complex.neg_re]; ring

theorem sup_neg_le (z : ℂ) :
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 18 => Lside k (-z)) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 18 => Lside k z) := by
  refine Finset.sup'_le _ _ (fun k _ => ?_)
  refine Finset.le_sup'_of_le _ (b := ⟨(k + 9) % 18, Nat.mod_lt _ (by norm_num)⟩)
    (Finset.mem_univ _) ?_
  rw [Lside_neg, ← Lside_shift]

theorem p18norm_neg (z : ℂ) : p18norm (-z) = p18norm z := by
  unfold p18norm
  congr 1
  apply le_antisymm (sup_neg_le z)
  simpa using sup_neg_le (-z)

theorem p18norm_zero : p18norm 0 = 0 := by
  unfold p18norm
  simp [Lside]

/-- The unit-distance graph of the plane `ℂ ≅ ℝ²` under the P₁₈-norm. -/
def unitGraph : SimpleGraph ℂ where
  Adj x y := x ≠ y ∧ p18norm (x - y) = 1
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [← neg_sub, p18norm_neg]; exact h.2⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-- Part A: a finite (or arbitrary) family of points whose prescribed edges all have
P₁₈-length 1, and which admits no proper 4-colouring, forces `χ(ℝ², P₁₈) ≥ 5`. -/
theorem five_le_chromaticNumber {ι : Type*} (p : ι → ℂ) (E : ι → ι → Prop)
    (hE : ∀ i j, E i j → p18norm (p i - p j) = 1)
    (hnc : ¬ ∃ c : ι → Fin 4, ∀ i j, E i j → c i ≠ c j) :
    5 ≤ unitGraph.chromaticNumber := by
  by_contra hlt
  push Not at hlt
  have h4 : unitGraph.chromaticNumber ≤ 4 := Order.le_of_lt_add_one hlt
  obtain ⟨C⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.1 h4
  refine hnc ⟨fun i => C (p i), fun i j hij => C.valid ⟨fun h => ?_, hE i j hij⟩⟩
  have := hE i j hij
  rw [h, sub_self, p18norm_zero] at this
  exact zero_ne_one this

/-- Same conclusion, phrased directly: every 4-colouring of the plane has a monochromatic
pair at P₁₈-distance 1. -/
theorem no_four_colouring {ι : Type*} (p : ι → ℂ) (E : ι → ι → Prop)
    (hE : ∀ i j, E i j → p18norm (p i - p j) = 1)
    (hnc : ¬ ∃ c : ι → Fin 4, ∀ i j, E i j → c i ≠ c j) :
    ∀ f : ℂ → Fin 4, ∃ x y : ℂ, p18norm (x - y) = 1 ∧ f x = f y := by
  intro f
  by_contra h
  push Not at h
  exact hnc ⟨fun i => f (p i), fun i j hij => h _ _ (hE i j hij)⟩

end

end P18
