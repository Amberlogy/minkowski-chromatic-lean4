/-
The main theorem: `χ(ℝ², P₁₈) ≥ 5`, assuming the unsatisfiability of `g9cnf`.

`g9cnf` is printed by `lake exe emit_cnf` (byte-identical to `multi/n09/certify/G_tri.cnf`),
and its unsatisfiability is certified externally by the verified checker `cake_lpr`
on `G_tri.lrat` (Part D). The hypothesis `hunsat` is exactly that certified statement.
-/
import P18.Plane
import P18.Encoding

namespace P18

open Data

/-- Distinct colours `a, b, c` can be permuted to `0, 1, 2`. -/
def relabel (a b c x : Fin 4) : Fin 4 :=
  if x = a then 0 else if x = b then 1 else if x = c then 2 else 3

theorem relabel_inj : ∀ a b c x y : Fin 4, a ≠ b → a ≠ c → b ≠ c →
    relabel a b c x = relabel a b c y → x = y := by decide

theorem relabel_abc : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
    relabel a b c a = 0 ∧ relabel a b c b = 1 ∧ relabel a b c c = 2 := by decide

/-- Triangle symmetry breaking: `{525, 582, 610}` is a triangle of G₉. -/
theorem colourable_tri (c : ℕ → Fin 4) (hc : ∀ e ∈ edges, c e.1 ≠ c e.2) :
    ∃ c' : ℕ → Fin 4, (∀ e ∈ edges, c' e.1 ≠ c' e.2) ∧ c' 525 = 0 ∧ c' 582 = 1 ∧ c' 610 = 2 := by
  obtain ⟨h1, h2, h3⟩ := tri_edges
  have hab := hc _ h1
  have hac := hc _ h2
  have hbc := hc _ h3
  refine ⟨fun i => relabel (c 525) (c 582) (c 610) (c i), fun e he heq => hc e he ?_, ?_⟩
  · exact relabel_inj _ _ _ _ _ hab hac hbc heq
  · exact relabel_abc _ _ _ hab hac hbc

theorem edges_bound : ∀ e ∈ edges, e.1 < nv ∧ e.2 < nv := by
  intro e he
  have h := edges_lt
  rw [List.all_eq_true] at h
  simpa using h e he

/-- The 612 points of G₉ in the plane `ℂ ≅ ℝ²`. -/
noncomputable def G9pt (i : ℕ) : ℂ := embed (pts.getD i [])

/-- **Main theorem.** If the CNF `g9cnf` (= `G_tri.cnf`) is unsatisfiable, then the plane with
the regular-18-gon norm has chromatic number at least 5. -/
theorem chi_P18_ge_five (hunsat : ¬ Sat g9cnf) : 5 ≤ unitGraph.chromaticNumber := by
  apply five_le_chromaticNumber G9pt (fun i j => (i, j) ∈ edges)
  · intro i j hij
    rw [G9pt, G9pt, ← neg_sub, p18norm_neg]
    exact edge_unit (i, j) hij
  · rintro ⟨c, hc⟩
    obtain ⟨c', hc', h0, h1, h2⟩ := colourable_tri c (fun e he => hc e.1 e.2 he)
    exact hunsat ((cnf_sat_iff nv edges 525 582 610 edges_bound (by decide)).2
      ⟨c', hc', h0, h1, h2⟩)

/-- Plane-colouring form of the main theorem. -/
theorem no_four_colouring_P18 (hunsat : ¬ Sat g9cnf) :
    ∀ f : ℂ → Fin 4, ∃ x y : ℂ, p18norm (x - y) = 1 ∧ f x = f y := by
  apply no_four_colouring G9pt (fun i j => (i, j) ∈ edges)
  · intro i j hij
    rw [G9pt, G9pt, ← neg_sub, p18norm_neg]
    exact edge_unit (i, j) hij
  · rintro ⟨c, hc⟩
    obtain ⟨c', hc', h0, h1, h2⟩ := colourable_tri c (fun e he => hc e.1 e.2 he)
    exact hunsat ((cnf_sat_iff nv edges 525 582 610 edges_bound (by decide)).2
      ⟨c', hc', h0, h1, h2⟩)

end P18
