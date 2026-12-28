-- relation: refutes
import Mathlib
import Defs.Local
open PierceBirkhoff

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex. -/
theorem relation :
    (∀ n : ℕ, 30 ≤ n → ∃ F : (Fin n → ℝ) → ℝ, IsPiecewiseMvPolynomial F ∧
      ¬ (∃ (ι κ : Type) (g : ι → κ → MvPolynomial (Fin n) ℝ), Finite ι ∧ Finite κ ∧
        ∀ x, F x = ⨆ i, ⨅ j, MvPolynomial.eval x (g i j))) → ¬ (∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ), IsPiecewiseMvPolynomial f →
      ∃ (ι κ : Type) (g : ι → κ → MvPolynomial (Fin n) ℝ), Finite ι ∧ Finite κ ∧
        ∀ x, f x = ⨆ i, ⨅ j, MvPolynomial.eval x (g i j)) := by
  intro witnesses h
  obtain ⟨F, hp, hnon⟩ := witnesses 30 (le_refl 30)
  exact hnon (h F hp)
