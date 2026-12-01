/-
The unit-distance graph of `(ℂ, gauge P)` for the regular `2n`-gon `P`, for every `n ≥ 2`.
-/
import P18.Gauge

open Complex

namespace RegPoly

noncomputable section

variable {n : ℕ} [hn : Fact (2 ≤ n)]
include hn

theorem pnorm_neg_le (z : ℂ) : pnorm n (-z) ≤ pnorm n z := by
  rw [pnorm_le_iff]
  intro k
  have h1 := (pnorm_le_iff z (pnorm n z)).1 le_rfl (k + n)
  rw [L_add_n] at h1
  have : L n k (-z) = -L n k z := by
    simpa using L_comb (n := n) k (-1) 0 z 0
  linarith

theorem pnorm_neg (z : ℂ) : pnorm n (-z) = pnorm n z :=
  le_antisymm (pnorm_neg_le z) (by simpa using pnorm_neg_le (n := n) (-z))

theorem pnorm_zero : pnorm n 0 = 0 := by
  apply le_antisymm _ (pnorm_nonneg 0)
  rw [pnorm_le_iff]; intro k; simp [L]

theorem pnorm_eq_one_of {z : ℂ} (hle : ∀ k : ℕ, k < 2 * n → L n k z ≤ h n)
    (heq : ∃ k : ℕ, k < 2 * n ∧ L n k z = h n) : pnorm n z = 1 := by
  unfold pnorm
  rw [div_eq_one_iff_eq h_pos.ne']
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun k _ => hle k k.isLt)
  · obtain ⟨k, hk, he⟩ := heq
    exact Finset.le_sup'_of_le _ (b := ⟨k, hk⟩) (Finset.mem_univ _) he.ge

variable (n) in
/-- The unit-distance graph of the plane `ℂ ≅ ℝ²` for the norm with unit ball `P`. -/
def gaugeGraph : SimpleGraph ℂ where
  Adj x y := x ≠ y ∧ gauge (P n) (x - y) = 1
  symm := ⟨fun x y h => ⟨h.1.symm, by
    rw [gauge_eq, ← neg_sub, pnorm_neg, ← gauge_eq]; exact h.2⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

theorem five_le_chromaticNumber {ι : Type*} (p : ι → ℂ) (E : ι → ι → Prop)
    (hE : ∀ i j, E i j → pnorm n (p i - p j) = 1)
    (hnc : ¬ ∃ c : ι → Fin 4, ∀ i j, E i j → c i ≠ c j) :
    5 ≤ (gaugeGraph n).chromaticNumber := by
  by_contra hlt
  push Not at hlt
  have h4 : (gaugeGraph n).chromaticNumber ≤ 4 := Order.le_of_lt_add_one hlt
  obtain ⟨C⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.1 h4
  refine hnc ⟨fun i => C (p i), fun i j hij => C.valid ⟨fun h => ?_, ?_⟩⟩
  · have := hE i j hij
    rw [h, sub_self, pnorm_zero] at this
    exact zero_ne_one this
  · rw [gauge_eq]; exact hE i j hij

end

end RegPoly
