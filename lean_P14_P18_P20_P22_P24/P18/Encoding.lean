/-
Part C: the CNF `cnf nv edges [t₀, t₁, t₂]` is satisfiable iff the graph has a proper
4-colouring with `tᵢ ↦ i`.
-/
import Mathlib
import P18.Basic

namespace P18

/-- DIMACS variable "vertex `i` has colour `c`", as a natural number. -/
def vn (i c : ℕ) : ℕ := 4 * i + c + 1

theorem litTrue_var (τ : ℕ → Bool) (i c : ℕ) : litTrue τ (var i c) = τ (vn i c) := by
  unfold litTrue var vn
  rw [if_pos (by omega)]
  congr 1

theorem litTrue_neg_var (τ : ℕ → Bool) (i c : ℕ) : litTrue τ (-var i c) = !τ (vn i c) := by
  unfold litTrue var vn
  rw [if_neg (by omega)]
  simp only [neg_neg]
  congr 2

/-- Truth value of the seven clauses of one vertex. -/
def vsem (b₀ b₁ b₂ b₃ : Bool) : Bool :=
  (b₀ || b₁ || b₂ || b₃) && (!b₀ || !b₁) && (!b₀ || !b₂) && (!b₀ || !b₃) &&
    (!b₁ || !b₂) && (!b₁ || !b₃) && (!b₂ || !b₃)

theorem vertexClauses_sem (τ : ℕ → Bool) (i : ℕ) :
    (∀ C ∈ vertexClauses i, ∃ l ∈ C, litTrue τ l = true) ↔
      vsem (τ (vn i 0)) (τ (vn i 1)) (τ (vn i 2)) (τ (vn i 3)) = true := by
  have : (∀ C ∈ vertexClauses i, ∃ l ∈ C, litTrue τ l = true) ↔
      ((vertexClauses i).all (fun C => C.any (litTrue τ))) = true := by
    simp [List.all_eq_true, List.any_eq_true]
  rw [this]
  simp only [vertexClauses, List.all_cons, List.any_cons, List.all_nil, List.any_nil,
    litTrue_var, litTrue_neg_var, Bool.or_false, Bool.and_true]
  generalize τ (vn i 0) = b₀
  generalize τ (vn i 1) = b₁
  generalize τ (vn i 2) = b₂
  generalize τ (vn i 3) = b₃
  revert b₀ b₁ b₂ b₃
  decide

theorem mem_cnf {nv : ℕ} {edges : List (ℕ × ℕ)} {t₀ t₁ t₂ : ℕ} {C : List ℤ} :
    C ∈ cnf nv edges [t₀, t₁, t₂] ↔
      (∃ i < nv, C ∈ vertexClauses i) ∨
      (C = [var t₀ 0] ∨ C = [var t₁ 1] ∨ C = [var t₂ 2]) ∨
      (∃ e ∈ edges, ∃ c < 4, C = [-var e.1 c, -var e.2 c]) := by
  simp [cnf, List.mem_flatMap, List.zipIdx, edgeClauses, List.mem_range, eq_comm, or_assoc]

def colOfB (b₀ b₁ b₂ : Bool) : Fin 4 := if b₀ then 0 else if b₁ then 1 else if b₂ then 2 else 3

/-- The colouring read off an assignment: the first colour whose variable is true. -/
def colOf (τ : ℕ → Bool) (i : ℕ) : Fin 4 := colOfB (τ (vn i 0)) (τ (vn i 1)) (τ (vn i 2))

theorem colOfB_true : ∀ b₀ b₁ b₂ b₃ : Bool, vsem b₀ b₁ b₂ b₃ = true →
    ![b₀, b₁, b₂, b₃] (colOfB b₀ b₁ b₂) = true := by decide

theorem colOfB_uniq : ∀ b₀ b₁ b₂ b₃ : Bool, vsem b₀ b₁ b₂ b₃ = true → ∀ c : Fin 4,
    ![b₀, b₁, b₂, b₃] c = true → colOfB b₀ b₁ b₂ = c := by decide

/-- The assignment of a colouring. -/
def asgOf (col : ℕ → Fin 4) (n : ℕ) : Bool := decide ((col ((n - 1) / 4)).val = (n - 1) % 4)

theorem asgOf_vn (col : ℕ → Fin 4) (i c : ℕ) (hc : c < 4) :
    asgOf col (vn i c) = decide ((col i).val = c) := by
  unfold asgOf vn
  have h1 : (4 * i + c + 1 - 1) / 4 = i := by omega
  have h2 : (4 * i + c + 1 - 1) % 4 = c := by omega
  rw [h1, h2]

theorem vsem_col : ∀ x : Fin 4,
    vsem (decide (x.val = 0)) (decide (x.val = 1)) (decide (x.val = 2)) (decide (x.val = 3)) =
      true := by decide

theorem cnf_sat_iff (nv : ℕ) (edges : List (ℕ × ℕ)) (t₀ t₁ t₂ : ℕ)
    (hE : ∀ e ∈ edges, e.1 < nv ∧ e.2 < nv) (ht : t₀ < nv ∧ t₁ < nv ∧ t₂ < nv) :
    Sat (cnf nv edges [t₀, t₁, t₂]) ↔
      ∃ c : ℕ → Fin 4, (∀ e ∈ edges, c e.1 ≠ c e.2) ∧ c t₀ = 0 ∧ c t₁ = 1 ∧ c t₂ = 2 := by
  constructor
  · rintro ⟨τ, hτ⟩
    have hv : ∀ i < nv, vsem (τ (vn i 0)) (τ (vn i 1)) (τ (vn i 2)) (τ (vn i 3)) = true :=
      fun i hi => (vertexClauses_sem τ i).1 (fun C hC => hτ C (mem_cnf.2 (Or.inl ⟨i, hi, hC⟩)))
    have hvec : ∀ i (c : Fin 4), ![τ (vn i 0), τ (vn i 1), τ (vn i 2), τ (vn i 3)] c =
        τ (vn i c) := by
      intro i c; fin_cases c <;> rfl
    have hown : ∀ i < nv, τ (vn i (colOf τ i)) = true := by
      intro i hi
      rw [← hvec]
      exact colOfB_true _ _ _ _ (hv i hi)
    have huniq : ∀ i < nv, ∀ c : Fin 4, τ (vn i c) = true → colOf τ i = c := by
      intro i hi c h
      rw [← hvec] at h
      exact colOfB_uniq _ _ _ _ (hv i hi) c h
    have hunit : ∀ t c, [var t c] ∈ cnf nv edges [t₀, t₁, t₂] → τ (vn t c) = true := by
      intro t c hm
      obtain ⟨l, hl, h⟩ := hτ _ hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      subst hl
      rwa [litTrue_var] at h
    refine ⟨colOf τ, fun e he heq => ?_, ?_, ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hE e he
      obtain ⟨l, hl, h⟩ := hτ _ (mem_cnf.2 (Or.inr (Or.inr ⟨e, he, (colOf τ e.1).val,
        (colOf τ e.1).isLt, rfl⟩)))
      have a := hown _ h1
      have b := hown _ h2
      rw [← heq] at b
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp_all [litTrue_neg_var]
    · exact huniq _ ht.1 0 (hunit _ 0 (mem_cnf.2 (Or.inr (Or.inl (Or.inl rfl)))))
    · exact huniq _ ht.2.1 1 (hunit _ 1 (mem_cnf.2 (Or.inr (Or.inl (Or.inr (Or.inl rfl))))))
    · exact huniq _ ht.2.2 2 (hunit _ 2 (mem_cnf.2 (Or.inr (Or.inl (Or.inr (Or.inr rfl))))))
  · rintro ⟨col, hcol, h₀, h₁, h₂⟩
    refine ⟨asgOf col, fun C hC => ?_⟩
    rcases mem_cnf.1 hC with ⟨i, -, hCi⟩ | hfix | ⟨e, he, c, hc, rfl⟩
    · refine (vertexClauses_sem (asgOf col) i).2 ?_ C hCi
      rw [asgOf_vn _ _ _ (by norm_num), asgOf_vn _ _ _ (by norm_num),
        asgOf_vn _ _ _ (by norm_num), asgOf_vn _ _ _ (by norm_num)]
      exact vsem_col _
    · rcases hfix with rfl | rfl | rfl <;>
        exact ⟨_, List.mem_singleton_self _, by
          rw [litTrue_var, asgOf_vn _ _ _ (by norm_num)]; simp [h₀, h₁, h₂]⟩
    · have hne := hcol e he
      by_contra hh
      push Not at hh
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        litTrue_neg_var, asgOf_vn col _ _ hc, Bool.not_eq_true, Bool.not_eq_false',
        decide_eq_true_eq] at hh
      exact hne (Fin.ext (hh.1.trans hh.2.symm))

end P18
