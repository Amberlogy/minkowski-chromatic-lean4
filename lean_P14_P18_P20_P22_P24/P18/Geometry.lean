/-
Part B: every edge of G₉ has P₁₈-length exactly 1.
-/
import P18.Defs
import P18.Check

open Complex

namespace P18

noncomputable section

/-- `α = 2cos(π/9)`. -/
def α : ℝ := 2 * Real.cos θ

theorem cos_three_θ : Real.cos (3 * θ) = 1 / 2 := by
  rw [show 3 * θ = Real.pi / 3 by unfold θ; ring, Real.cos_pi_div_three]

theorem alpha_cube : α ^ 3 = 3 * α + 1 := by
  have h := Real.cos_three_mul θ
  rw [cos_three_θ] at h
  unfold α
  linear_combination (-2 : ℝ) * h

theorem half_le_cos_θ : 1 / 2 ≤ Real.cos θ := by
  rw [← Real.cos_pi_div_three]
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · unfold θ; positivity
  · linarith [Real.pi_pos]
  · unfold θ; linarith [Real.pi_pos]

theorem one_le_alpha : 1 ≤ α := by unfold α; linarith [half_le_cos_θ]

/-- Value of `a + bα + cα²`. -/
def ev (x : A3) : ℝ := x.a + x.b * α + x.c * α ^ 2

@[simp] theorem ev_add (x y : A3) : ev (x.add y) = ev x + ev y := by
  simp [ev, A3.add]; ring

@[simp] theorem ev_sub (x y : A3) : ev (x.sub y) = ev x - ev y := by
  simp [ev, A3.sub]; ring

@[simp] theorem ev_smul (k : ℤ) (x : A3) : ev (A3.smul k x) = k * ev x := by
  simp [ev, A3.smul]; ring

theorem ev_mulα (x : A3) : ev (A3.mulα x) = α * ev x := by
  simp only [ev, A3.mulα]
  push_cast
  linear_combination (-(x.c : ℝ)) * alpha_cube

theorem Dtab_rec : ∀ m, m < 16 →
    Dtab.getD (m + 2) A3.zero = (A3.mulα (Dtab.getD (m + 1) A3.zero)).sub (Dtab.getD m A3.zero) := by
  decide

theorem cos_rec (m : ℕ) :
    Real.cos (((m + 2 : ℕ) : ℝ) * θ) =
      2 * Real.cos θ * Real.cos (((m + 1 : ℕ) : ℝ) * θ) - Real.cos ((m : ℝ) * θ) := by
  have h1 := Real.cos_add (((m + 1 : ℕ) : ℝ) * θ) θ
  have h2 := Real.cos_sub (((m + 1 : ℕ) : ℝ) * θ) θ
  have e1 : ((m + 1 : ℕ) : ℝ) * θ + θ = ((m + 2 : ℕ) : ℝ) * θ := by push_cast; ring
  have e2 : ((m + 1 : ℕ) : ℝ) * θ - θ = (m : ℝ) * θ := by push_cast; ring
  rw [e1] at h1
  rw [e2] at h2
  linarith

theorem Dtab_spec : ∀ m, m < 18 → ev (Dtab.getD m A3.zero) = 2 * Real.cos ((m : ℝ) * θ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    match m, ih, hm with
    | 0, _, _ => simp [Dtab, ev]
    | 1, _, _ => simp [Dtab, ev, α]
    | m + 2, ih, hm =>
      rw [Dtab_rec m (by omega), ev_sub, ev_mulα, ih (m + 1) (by omega) (by omega),
        ih m (by omega) (by omega), cos_rec]
      unfold α
      push_cast
      ring

theorem D_spec (m : ℤ) : ev (D m) = 2 * Real.cos ((m : ℝ) * θ) := by
  have h0 : 0 ≤ m % 18 := Int.emod_nonneg m (by norm_num)
  have h1 : m % 18 < 18 := Int.emod_lt_of_pos m (by norm_num)
  unfold D
  rw [Dtab_spec _ (by omega)]
  have hc : (((m % 18).toNat : ℕ) : ℝ) = ((m % 18 : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  rw [hc]
  have hm : (m : ℝ) * θ = ((m % 18 : ℤ) : ℝ) * θ + ((m / 18 : ℤ) : ℝ) * (2 * Real.pi) := by
    have h18 : m = m % 18 + 18 * (m / 18) := by omega
    have : (m : ℝ) = ((m % 18 : ℤ) : ℝ) + 18 * ((m / 18 : ℤ) : ℝ) := by
      exact_mod_cast h18
    rw [this]; unfold θ; ring
  rw [hm, Real.cos_add_int_mul_two_pi]

theorem ζ_pow (j : ℕ) : ζ ^ j = Complex.exp (((j : ℝ) * θ : ℝ) * I) := by
  rw [ζ, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem conj_ζ_pow (k : ℕ) : (starRingEnd ℂ) (ζ ^ k) = Complex.exp (((-(k : ℝ) * θ) : ℝ) * I) := by
  rw [ζ_pow, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

theorem re_term (j k : ℕ) :
    (ζ ^ j * (starRingEnd ℂ) (ζ ^ k)).re = Real.cos ((((j : ℤ) - k : ℤ) : ℝ) * θ) := by
  rw [ζ_pow, conj_ζ_pow, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    Complex.exp_ofReal_mul_I_re]
  congr 1
  push_cast
  ring

/-- The point represented by the stored vector `S`: `(∑_{j<6} S_j ζ^j) / sc`. -/
def embed (S : List ℤ) : ℂ :=
  ((1 / (sc : ℝ) : ℝ) : ℂ) * ∑ j : Fin 6, ((coord S j : ℤ) : ℂ) * ζ ^ (j : ℕ)

theorem re_sum_mul (S : List ℤ) (k : ℕ) :
    ((∑ j : Fin 6, ((coord S j : ℤ) : ℂ) * ζ ^ (j : ℕ)) * (starRingEnd ℂ) (ζ ^ k)).re =
      ∑ j : Fin 6, (coord S j : ℝ) * Real.cos (((((j : ℕ) : ℤ) - k : ℤ) : ℝ) * θ) := by
  rw [Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_assoc, ← Complex.ofReal_intCast, Complex.re_ofReal_mul, re_term]

theorem ev_Ek (k j : ℕ) :
    ev (Ek k j) = 2 * Real.cos ((((j : ℤ) - k : ℤ) : ℝ) * θ) +
      2 * Real.cos ((((j : ℤ) - (k + 1 : ℕ) : ℤ) : ℝ) * θ) := by
  unfold Ek
  rw [ev_add, D_spec, D_spec]
  push_cast
  ring_nf

theorem Mk_spec (k : ℕ) (S : List ℤ) : ev (Mk k S) = 2 * sc * Lside k (embed S) := by
  have e : ∀ (s w : ℂ), ((((1 / (sc : ℝ)) : ℝ) : ℂ) * s * w).re = (1 / (sc : ℝ)) * (s * w).re := by
    intro s w; rw [mul_assoc, Complex.re_ofReal_mul]
  unfold Lside embed
  rw [e, e, re_sum_mul, re_sum_mul]
  simp only [Mk, ev_add, ev_smul, ev_Ek, Fin.sum_univ_six]
  simp only [sc]
  norm_num
  ring_nf

/-! ### Rational bounds for `α` -/

theorem g_lo :
    (Data.alphaLo : ℤ) ^ 3 - 3 * Data.alphaLo * (Data.pw : ℤ) ^ 2 - (Data.pw : ℤ) ^ 3 < 0 := by
  decide +kernel

theorem g_hi :
    0 < (Data.alphaHi : ℤ) ^ 3 - 3 * Data.alphaHi * (Data.pw : ℤ) ^ 2 - (Data.pw : ℤ) ^ 3 := by
  decide +kernel

theorem pw_le_lo : Data.pw ≤ Data.alphaLo := by decide +kernel

theorem pw_pos : 0 < Data.pw := by decide +kernel

theorem pw_le_hi : Data.pw ≤ Data.alphaHi := by decide +kernel

theorem alpha_bounds :
    (Data.alphaLo : ℝ) < α * Data.pw ∧ α * Data.pw < Data.alphaHi := by
  set P : ℝ := ((Data.pw : ℕ) : ℝ)
  set X : ℝ := α * P
  have hP : 0 < P := by simp only [P]; exact_mod_cast pw_pos
  have hPL : P ≤ Data.alphaLo := by simp only [P]; exact_mod_cast pw_le_lo
  have hgX : X ^ 3 - 3 * X * P ^ 2 - P ^ 3 = 0 := by
    simp only [X]; linear_combination P ^ 3 * alpha_cube
  have hXP : P ≤ X := by simp only [X]; nlinarith [one_le_alpha]
  have hlo : (Data.alphaLo : ℝ) ^ 3 - 3 * Data.alphaLo * P ^ 2 - P ^ 3 < 0 := by
    simp only [P]; exact_mod_cast g_lo
  have hhi : 0 < (Data.alphaHi : ℝ) ^ 3 - 3 * Data.alphaHi * P ^ 2 - P ^ 3 := by
    simp only [P]; exact_mod_cast g_hi
  constructor
  · by_contra h
    push Not at h
    set L : ℝ := ((Data.alphaLo : ℕ) : ℝ)
    have hq : 0 ≤ L ^ 2 + L * X + X ^ 2 - 3 * P ^ 2 := by nlinarith
    have := mul_nonneg (sub_nonneg.2 h) hq
    nlinarith
  · by_contra h
    push Not at h
    set H : ℝ := ((Data.alphaHi : ℕ) : ℝ)
    have hHP : P ≤ H := by simp only [P, H]; exact_mod_cast pw_le_hi
    have hq : 0 ≤ X ^ 2 + X * H + H ^ 2 - 3 * P ^ 2 := by nlinarith
    have := mul_nonneg (sub_nonneg.2 h) hq
    nlinarith

theorem nonnegB_spec (x : A3) (h : nonnegB x = true) : 0 ≤ ev x := by
  obtain ⟨hL, hH⟩ := alpha_bounds
  set P : ℝ := ((Data.pw : ℕ) : ℝ)
  set L : ℝ := ((Data.alphaLo : ℕ) : ℝ)
  set H : ℝ := ((Data.alphaHi : ℕ) : ℝ)
  set X : ℝ := α * P
  have hP : 0 < P := by simp only [P]; exact_mod_cast pw_pos
  have hL0 : 0 < L := lt_of_lt_of_le hP (by simp only [P, L]; exact_mod_cast pw_le_lo)
  unfold nonnegB at h
  simp only [decide_eq_true_eq] at h
  have key : ev x * (P * P) = x.a * (P * P) + x.b * P * X + x.c * (X * X) := by
    simp only [ev, X]; ring
  have hb : (x.b : ℝ) * P * (if 0 ≤ x.b then (Data.alphaLo : ℤ) else (Data.alphaHi : ℤ) : ℤ) ≤
      x.b * P * X := by
    split_ifs with hb
    · push_cast
      have : (0 : ℝ) ≤ x.b * P := mul_nonneg (by exact_mod_cast hb) hP.le
      exact mul_le_mul_of_nonneg_left hL.le this
    · push_cast
      have : (x.b : ℝ) * P ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by push Not at hb; exact_mod_cast hb.le) hP.le
      exact mul_le_mul_of_nonpos_left hH.le this
  have hc : (x.c : ℝ) * (if 0 ≤ x.c then (Data.alphaLo : ℤ) * (Data.alphaLo : ℤ) else
      (Data.alphaHi : ℤ) * (Data.alphaHi : ℤ) : ℤ) ≤ x.c * (X * X) := by
    split_ifs with hc
    · push_cast
      exact mul_le_mul_of_nonneg_left (mul_self_le_mul_self hL0.le hL.le) (by exact_mod_cast hc)
    · push_cast
      exact mul_le_mul_of_nonpos_left
        (mul_self_le_mul_self (hL0.trans hL).le hH.le) (by push Not at hc; exact_mod_cast hc.le)
  have hsum : (0 : ℝ) ≤ x.a * (P * P) + x.b * P * X + x.c * (X * X) := by
    have h' : (0 : ℝ) ≤ ((x.a * ((Data.pw : ℤ) * (Data.pw : ℤ)) +
        x.b * (Data.pw : ℤ) * (if 0 ≤ x.b then (Data.alphaLo : ℤ) else (Data.alphaHi : ℤ)) +
        x.c * (if 0 ≤ x.c then (Data.alphaLo : ℤ) * (Data.alphaLo : ℤ) else
          (Data.alphaHi : ℤ) * (Data.alphaHi : ℤ)) : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at h' hb hc ⊢
    linarith
  have := key ▸ hsum
  exact nonneg_of_mul_nonneg_left this (mul_pos hP hP)

theorem isZero_spec (x : A3) (h : x.isZero = true) : ev x = 0 := by
  obtain ⟨a, b, c⟩ := x
  simp [A3.isZero] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  simp [ev]

theorem ev_target : ev target = 2 * sc * hside := by
  simp [ev, target, hside, α, sc]; ring

theorem hside_pos : 0 < hside := by unfold hside; linarith [half_le_cos_θ]

theorem p18norm_eq_one {z : ℂ} (hle : ∀ k : ℕ, k < 18 → Lside k z ≤ hside)
    (heq : ∃ k : ℕ, k < 18 ∧ Lside k z = hside) : p18norm z = 1 := by
  unfold p18norm
  rw [div_eq_one_iff_eq hside_pos.ne']
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun k _ => hle k k.isLt)
  · obtain ⟨k, hk, he⟩ := heq
    exact Finset.le_sup'_of_le _ (b := ⟨k, hk⟩) (Finset.mem_univ _) he.ge

theorem unitB_spec (S : List ℤ) (h : unitB S = true) : p18norm (embed S) = 1 := by
  unfold unitB at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range] at h
  obtain ⟨hall, k, hk, hz⟩ := h
  have hsc : (0 : ℝ) < 2 * sc := by simp [sc]
  apply p18norm_eq_one
  · intro k hk
    have := nonnegB_spec _ (hall k hk)
    rw [ev_sub, ev_target, Mk_spec] at this
    nlinarith
  · refine ⟨k, hk, ?_⟩
    have := isZero_spec _ hz
    rw [ev_sub, ev_target, Mk_spec] at this
    have h2 : 2 * (sc : ℝ) * (hside - Lside k (embed S)) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 hsc.ne'
    · linarith

theorem coord_subL (T S : List ℤ) (j : Fin 6) :
    coord (subL T S) j = coord T j - coord S j := by
  fin_cases j <;> rfl

theorem embed_subL (T S : List ℤ) : embed (subL T S) = embed T - embed S := by
  simp only [embed, coord_subL, Fin.sum_univ_six]
  push_cast
  ring

/-- Part B. -/
theorem edge_unit (e : ℕ × ℕ) (he : e ∈ Data.edges) :
    p18norm (embed (Data.pts.getD e.2 []) - embed (Data.pts.getD e.1 [])) = 1 := by
  have h := edgeB_ok
  unfold edgeB at h
  rw [List.all_eq_true] at h
  rw [← embed_subL]
  exact unitB_spec _ (h e he)

end

end P18
