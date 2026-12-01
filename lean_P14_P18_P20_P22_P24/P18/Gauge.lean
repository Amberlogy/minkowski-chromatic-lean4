/-
Part E: the norm bridge.  For the regular `2n`-gon `P = conv {ζ^k : k < 2n}`, `ζ = exp(iπ/n)`,
the Minkowski functional (`gauge`) equals `max_k L_k / h`.
-/
import Mathlib

open Complex Pointwise

namespace RegPoly

noncomputable section

variable (n : ℕ)

def θ : ℝ := Real.pi / n

def ζ : ℂ := Complex.exp (θ n * I)

/-- Support functional of side `k` (from `ζ^k` to `ζ^(k+1)`), up to the factor `h`. -/
def L (k : ℕ) (z : ℂ) : ℝ :=
  (z * (starRingEnd ℂ) (ζ n ^ k)).re + (z * (starRingEnd ℂ) (ζ n ^ (k + 1))).re

def h : ℝ := 1 + Real.cos (θ n)

/-- The regular `2n`-gon. -/
def P : Set ℂ := convexHull ℝ (Set.range fun k : Fin (2 * n) => ζ n ^ (k : ℕ))

theorem univ_nonempty' [hn : Fact (2 ≤ n)] : (Finset.univ : Finset (Fin (2 * n))).Nonempty :=
  ⟨⟨0, by have := hn.out; omega⟩, Finset.mem_univ _⟩

/-- `‖z‖ = max_k L_k(z) / h`. -/
def pnorm [Fact (2 ≤ n)] (z : ℂ) : ℝ :=
  (Finset.univ.sup' (univ_nonempty' n) (fun k : Fin (2 * n) => L n k z)) / h n

variable {n}

theorem ζ_pow (k : ℕ) : ζ n ^ k = Complex.exp (((k : ℝ) * θ n : ℝ) * I) := by
  rw [ζ, ← Complex.exp_nat_mul]; push_cast; ring_nf

theorem re_mul_conj (x y : ℝ) :
    (Complex.exp (x * I) * (starRingEnd ℂ) (Complex.exp (y * I))).re = Real.cos (x - y) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have : (x : ℂ) * I + (starRingEnd ℂ) ((y : ℂ) * I) = ((x - y : ℝ) : ℂ) * I := by
    simp [Complex.conj_ofReal]; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

theorem L_pow (k j : ℕ) :
    L n k (ζ n ^ j) = Real.cos (((j : ℝ) - k) * θ n) + Real.cos (((j : ℝ) - (k + 1)) * θ n) := by
  simp only [L, ζ_pow, re_mul_conj]; push_cast; ring_nf

theorem L_comb (k : ℕ) (a b : ℝ) (x y : ℂ) :
    L n k ((a : ℂ) * x + (b : ℂ) * y) = a * L n k x + b * L n k y := by
  simp only [L, add_mul, mul_assoc, Complex.add_re, Complex.re_ofReal_mul]; ring

theorem L_smul (k : ℕ) (a : ℝ) (x : ℂ) : L n k (a • x) = a * L n k x := by
  simpa [Complex.real_smul] using L_comb (n := n) k a 0 x 0

variable [hn : Fact (2 ≤ n)]
include hn

theorem n_pos : (0 : ℝ) < n := by
  have := hn.out; exact_mod_cast (show 0 < n by omega)

theorem θ_pos : 0 < θ n := div_pos Real.pi_pos n_pos

theorem θ_le : θ n ≤ Real.pi / 2 := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn.out
  exact div_le_div_of_nonneg_left Real.pi_pos.le two_pos this

theorem h_pos : 0 < h n := by
  have : 0 ≤ Real.cos (θ n) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [θ_pos (n := n), Real.pi_pos]) θ_le
  unfold h; linarith

theorem ζ_pow_n : ζ n ^ n = -1 := by
  rw [ζ_pow, show ((n : ℝ) * θ n : ℝ) = Real.pi by
    unfold θ; field_simp [n_pos (n := n).ne']]
  exact Complex.exp_pi_mul_I

theorem ζ_pow_two_n : ζ n ^ (2 * n) = 1 := by
  rw [mul_comm, pow_mul, ζ_pow_n]; norm_num

theorem ζ_pow_mod (k : ℕ) : ζ n ^ (k % (2 * n)) = ζ n ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k (2 * n), pow_add, pow_mul, ζ_pow_two_n, one_pow, mul_one]

theorem L_mod (k : ℕ) (z : ℂ) : L n (k % (2 * n)) z = L n k z := by
  have h1 : ζ n ^ (k % (2 * n) + 1) = ζ n ^ (k + 1) := by rw [pow_succ, ζ_pow_mod, pow_succ]
  simp only [L, ζ_pow_mod, h1]

theorem L_add_n (k : ℕ) (z : ℂ) : L n (k + n) z = -L n k z := by
  have h1 : ζ n ^ (k + n) = -ζ n ^ k := by rw [pow_add, ζ_pow_n]; ring
  have h2 : ζ n ^ (k + n + 1) = -ζ n ^ (k + 1) := by
    rw [show k + n + 1 = (k + 1) + n by omega, pow_add, ζ_pow_n]; ring
  simp only [L, h1, h2, map_neg, mul_neg, Complex.neg_re]; ring

theorem pnorm_le_iff (z : ℂ) (r : ℝ) : pnorm n z ≤ r ↔ ∀ k : ℕ, L n k z ≤ r * h n := by
  rw [pnorm, div_le_iff₀ h_pos, Finset.sup'_le_iff]
  constructor
  · intro H k
    rw [← L_mod]
    exact H ⟨k % (2 * n), Nat.mod_lt _ (by have := hn.out; omega)⟩ (Finset.mem_univ _)
  · intro H k _; exact H k

theorem pnorm_nonneg (z : ℂ) : 0 ≤ pnorm n z := by
  have hn2 := hn.out
  apply div_nonneg _ h_pos.le
  have a := Finset.le_sup' (fun k : Fin (2 * n) => L n k z)
    (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * n)))
  have b := Finset.le_sup' (fun k : Fin (2 * n) => L n k z)
    (Finset.mem_univ (⟨n, by omega⟩ : Fin (2 * n)))
  have c := L_add_n (n := n) 0 z
  simp only [zero_add] at c
  simp only at a b
  linarith

/-- For odd `2m - 1`, `cos((2m-1)π/(2n)) ≤ cos(π/(2n))`. -/
theorem cos_odd_le (m : ℤ) :
    Real.cos ((2 * (m : ℝ) - 1) * (Real.pi / (2 * n))) ≤ Real.cos (Real.pi / (2 * n)) := by
  have hn2 := hn.out
  have npos : (0 : ℝ) < n := n_pos
  have hpos : 0 < Real.pi / (2 * n) := by positivity
  set q := m / (2 * (n : ℤ))
  set r := m % (2 * (n : ℤ))
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr1 : r < 2 * n := Int.emod_lt_of_pos _ (by omega)
  have hm : m = 2 * n * q + r := by have := Int.emod_def m (2 * (n : ℤ)); linarith
  have key : (2 * (m : ℝ) - 1) * (Real.pi / (2 * n)) =
      (2 * (r : ℝ) - 1) * (Real.pi / (2 * n)) + (q : ℤ) * (2 * Real.pi) := by
    rw [hm]; push_cast; field_simp; ring
  rw [key, Real.cos_add_int_mul_two_pi]
  -- monotonicity on `[0, π]` for an odd multiple `s` with `1 ≤ s ≤ 2n`
  have mono : ∀ s : ℝ, 1 ≤ s → s ≤ 2 * n →
      Real.cos (s * (Real.pi / (2 * n))) ≤ Real.cos (Real.pi / (2 * n)) := by
    intro s hs1 hs2
    apply Real.cos_le_cos_of_nonneg_of_le_pi hpos.le
    · have : s * (Real.pi / (2 * n)) = Real.pi * (s / (2 * n)) := by ring
      rw [this]
      exact mul_le_of_le_one_right Real.pi_pos.le ((div_le_one (by positivity)).2 hs2)
    · exact le_mul_of_one_le_left hpos.le hs1
  rcases (show r = 0 ∨ (1 ≤ r ∧ r ≤ n) ∨ ((n : ℤ) < r ∧ r < 2 * n) by omega) with h0 | h1 | h2
  · rw [h0]; push_cast
    rw [show (2 * (0 : ℝ) - 1) * (Real.pi / (2 * n)) = -(Real.pi / (2 * n)) by ring, Real.cos_neg]
  · have a : (1 : ℝ) ≤ r := by exact_mod_cast h1.1
    have b : (r : ℝ) ≤ n := by exact_mod_cast h1.2
    exact mono _ (by linarith) (by linarith)
  · have a : (n : ℝ) + 1 ≤ r := by exact_mod_cast (show (n : ℤ) + 1 ≤ r by omega)
    have b : (r : ℝ) + 1 ≤ 2 * n := by exact_mod_cast (show r + 1 ≤ 2 * (n : ℤ) by omega)
    have e : (2 * (r : ℝ) - 1) * (Real.pi / (2 * n)) =
        -((2 * (2 * n - r : ℝ) + 1) * (Real.pi / (2 * n))) + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
      field_simp; ring
    rw [e, Real.cos_add_int_mul_two_pi, Real.cos_neg]
    exact mono _ (by linarith) (by linarith)

theorem L_vertex_le (k j : ℕ) : L n k (ζ n ^ j) ≤ h n := by
  rw [L_pow, h]
  obtain ⟨u, hu_def⟩ : ∃ u, u = ((j : ℝ) - k) * θ n - θ n / 2 := ⟨_, rfl⟩
  have e1 : ((j : ℝ) - k) * θ n = u + θ n / 2 := by rw [hu_def]; ring
  have e2 : ((j : ℝ) - (k + 1)) * θ n = u - θ n / 2 := by rw [hu_def]; ring
  have key : Real.cos (((j : ℝ) - k) * θ n) + Real.cos (((j : ℝ) - (k + 1)) * θ n) =
      2 * Real.cos u * Real.cos (θ n / 2) := by
    rw [e1, e2, Real.cos_add, Real.cos_sub]; ring
  have key2 : 1 + Real.cos (θ n) = 2 * Real.cos (θ n / 2) ^ 2 := by
    rw [Real.cos_sq (θ n / 2), show 2 * (θ n / 2) = θ n by ring]; ring
  rw [key, key2]
  have hc : 0 ≤ Real.cos (θ n / 2) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [θ_pos (n := n), Real.pi_pos])
      (by linarith [θ_le (n := n), Real.pi_pos])
  have hu : Real.cos u ≤ Real.cos (θ n / 2) := by
    have := cos_odd_le (n := n) ((j : ℤ) - k)
    have npos : (0 : ℝ) < n := n_pos
    have e4 : u = (2 * (((j : ℤ) - k : ℤ) : ℝ) - 1) * (Real.pi / (2 * n)) := by
      rw [hu_def, θ]; push_cast; field_simp
    have e5 : θ n / 2 = Real.pi / (2 * n) := by unfold θ; field_simp
    rw [e4, e5]; exact this
  nlinarith [mul_le_mul_of_nonneg_left hu hc]

theorem sector (z : ℂ) :
    ∃ k : ℕ, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ z = (A : ℂ) * ζ n ^ k + (B : ℂ) * ζ n ^ (k + 1) := by
  have tpos := θ_pos (n := n)
  have tle := θ_le (n := n)
  set φ := Complex.arg z + 2 * Real.pi
  have hφ : 0 < φ := by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
  set k := ⌊φ / θ n⌋₊
  have hk1 : (k : ℝ) * θ n ≤ φ := (le_div_iff₀ tpos).1 (Nat.floor_le (div_nonneg hφ.le tpos.le))
  have hk2 : φ < ((k : ℝ) + 1) * θ n := (div_lt_iff₀ tpos).1 (Nat.lt_floor_add_one _)
  set ψ := φ - k * θ n
  have hψ0 : 0 ≤ ψ := by simp only [ψ]; linarith
  have hψ1 : ψ < θ n := by simp only [ψ]; linarith
  have sθ : 0 < Real.sin (θ n) :=
    Real.sin_pos_of_pos_of_lt_pi tpos (by linarith [Real.pi_pos])
  refine ⟨k, ‖z‖ * (Real.sin (θ n - ψ) / Real.sin (θ n)), ‖z‖ * (Real.sin ψ / Real.sin (θ n)),
    mul_nonneg (norm_nonneg _) (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [Real.pi_pos])) sθ.le),
    mul_nonneg (norm_nonneg _) (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hψ0
      (by linarith [Real.pi_pos])) sθ.le), ?_⟩
  have hz : z = (‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * I) := by
    have : (φ : ℂ) * I = (Complex.arg z : ℂ) * I + 2 * Real.pi * I := by
      simp only [φ]; push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one,
      Complex.norm_mul_exp_arg_mul_I]
  have hsplit : Complex.exp ((φ : ℂ) * I) = ζ n ^ k * Complex.exp ((ψ : ℂ) * I) := by
    rw [ζ_pow, ← Complex.exp_add]; congr 1; simp only [ψ]; push_cast; ring
  have hψ : Complex.exp ((ψ : ℂ) * I) =
      ((Real.sin (θ n - ψ) / Real.sin (θ n) : ℝ) : ℂ) +
        ((Real.sin ψ / Real.sin (θ n) : ℝ) : ℂ) * ζ n := by
    apply Complex.ext
    · simp only [Complex.exp_ofReal_mul_I_re, Complex.add_re, Complex.ofReal_re,
        Complex.re_ofReal_mul, ζ]
      rw [Real.sin_sub]; field_simp; ring
    · simp only [Complex.exp_ofReal_mul_I_im, Complex.add_im, Complex.ofReal_im,
        Complex.im_ofReal_mul, ζ]
      rw [zero_add]; field_simp
  conv_lhs => rw [hz, hsplit, hψ]
  push_cast; ring

theorem vertex_mem (j : ℕ) : ζ n ^ j ∈ P n := by
  rw [← ζ_pow_mod]
  exact subset_convexHull ℝ _
    ⟨⟨j % (2 * n), Nat.mod_lt _ (by have := hn.out; omega)⟩, rfl⟩

theorem zero_mem : (0 : ℂ) ∈ P n := by
  have := (convex_convexHull ℝ _) (vertex_mem (n := n) 0) (vertex_mem (n := n) n)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rwa [ζ_pow_n, pow_zero, smul_neg, add_neg_cancel] at this

theorem P_subset (z : ℂ) (hz : z ∈ P n) : ∀ k : ℕ, L n k z ≤ h n := by
  revert z
  refine fun z hz => (convexHull_min ?_ ?_ hz : z ∈ {w : ℂ | ∀ k : ℕ, L n k w ≤ h n})
  · rintro _ ⟨j, rfl⟩ k; exact L_vertex_le k j
  · intro x hx y hy a b ha hb hab k
    have := L_comb (n := n) k a b x y
    simp only [Complex.real_smul] at this ⊢
    rw [this]
    have h1 := mul_le_mul_of_nonneg_left (hx k) ha
    have h2 := mul_le_mul_of_nonneg_left (hy k) hb
    have h3 : a * h n + b * h n = h n := by rw [← add_mul, hab, one_mul]
    linarith

theorem mem_P_of (z : ℂ) (hz : ∀ k : ℕ, L n k z ≤ h n) : z ∈ P n := by
  obtain ⟨k, A, B, hA, hB, rfl⟩ := sector (n := n) z
  have hL := hz k
  rw [L_comb, L_pow, L_pow] at hL
  have hhk : Real.cos (((k : ℝ) - k) * θ n) + Real.cos (((k : ℝ) - (k + 1)) * θ n) = h n := by
    rw [h, sub_self, zero_mul, Real.cos_zero, show ((k : ℝ) - (k + 1)) * θ n = -θ n by ring,
      Real.cos_neg]
  have hhk1 : Real.cos ((((k + 1 : ℕ) : ℝ) - k) * θ n) +
      Real.cos ((((k + 1 : ℕ) : ℝ) - (k + 1)) * θ n) = h n := by
    push_cast
    rw [h, show ((k : ℝ) + 1 - k) * θ n = θ n by ring, sub_self, zero_mul, Real.cos_zero]; ring
  rw [hhk, hhk1] at hL
  have hAB : A + B ≤ 1 := by nlinarith [h_pos (n := n)]
  have hconv := convex_convexHull ℝ (Set.range fun k : Fin (2 * n) => ζ n ^ (k : ℕ))
  rcases eq_or_lt_of_le (add_nonneg hA hB) with h0 | hpos
  · have hA0 : A = 0 := by linarith
    have hB0 : B = 0 := by linarith
    subst hA0; subst hB0; simpa using zero_mem (n := n)
  · have hw := hconv (vertex_mem (n := n) k) (vertex_mem (n := n) (k + 1))
      (div_nonneg hA hpos.le) (div_nonneg hB hpos.le) (by field_simp)
    have := hconv.smul_mem_of_zero_mem zero_mem hw ⟨hpos.le, hAB⟩
    show _ ∈ convexHull ℝ (Set.range fun k : Fin (2 * n) => ζ n ^ (k : ℕ))
    convert this using 1
    rw [smul_add, smul_smul, smul_smul]; simp only [Complex.real_smul]
    push_cast
    have hc : ((A : ℂ) + B) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp

/-- `z ∈ P ⟺ ‖z‖ ≤ 1`. -/
theorem mem_P_iff (z : ℂ) : z ∈ P n ↔ pnorm n z ≤ 1 := by
  rw [pnorm_le_iff, one_mul]
  exact ⟨P_subset z, mem_P_of z⟩

theorem mem_smul_P_iff (z : ℂ) {r : ℝ} (hr : 0 < r) : z ∈ r • P n ↔ pnorm n z ≤ r := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_P_iff, pnorm_le_iff, pnorm_le_iff]
  simp only [L_smul, one_mul]
  exact forall_congr' fun k => inv_mul_le_iff₀ hr

/-- **Norm bridge.** The Minkowski functional of `P = conv {ζ^k}` is `max_k L_k / h`. -/
theorem gauge_eq (z : ℂ) : gauge (P n) z = pnorm n z := by
  unfold gauge
  have hs : {r : ℝ | 0 < r ∧ z ∈ r • P n} = {r : ℝ | 0 < r ∧ pnorm n z ≤ r} := by
    ext r; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨hr, h⟩ => ⟨hr, (mem_smul_P_iff z hr).1 h⟩,
      fun ⟨hr, h⟩ => ⟨hr, (mem_smul_P_iff z hr).2 h⟩⟩
  rw [hs]
  rcases eq_or_lt_of_le (pnorm_nonneg (n := n) z) with h0 | hpos
  · rw [← h0]
    have : {r : ℝ | 0 < r ∧ 0 ≤ r} = Set.Ioi 0 := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_Ioi]; exact ⟨fun h => h.1, fun h => ⟨h, h.le⟩⟩
    rw [this, csInf_Ioi]
  · have : {r : ℝ | 0 < r ∧ pnorm n z ≤ r} = Set.Ici (pnorm n z) := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
      exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le hpos h, h⟩⟩
    rw [this, csInf_Ici]

end

instance : Fact (2 ≤ 9) := ⟨by norm_num⟩
instance : Fact (2 ≤ 10) := ⟨by norm_num⟩
instance : Fact (2 ≤ 12) := ⟨by norm_num⟩

end RegPoly
