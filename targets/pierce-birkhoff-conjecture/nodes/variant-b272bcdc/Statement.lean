import Mathlib
import Defs.Local
import Nodes.«variant-b272bcdc».Context
open PierceBirkhoff

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex. -/
/-- The 30-dimensional Lai–Lim–Ren counterexample persists in every larger dimension
by coordinate projection. The obstruction quantifies over all pairs of finite polynomial
index types, including empty types, exactly as in the registry's root. -/
theorem Opn.pierce_birkhoff_counterexamples_in_all_dimensions_from_thirty :
    ∀ n : ℕ, 30 ≤ n → ∃ F : (Fin n → ℝ) → ℝ, IsPiecewiseMvPolynomial F ∧
      ¬ (∃ (ι κ : Type) (g : ι → κ → MvPolynomial (Fin n) ℝ), Finite ι ∧ Finite κ ∧
        ∀ x, F x = ⨆ i, ⨅ j, MvPolynomial.eval x (g i j)) := by
  sorry
