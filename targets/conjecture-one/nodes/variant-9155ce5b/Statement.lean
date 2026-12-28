import Mathlib
import Defs.Local
import Nodes.«variant-9155ce5b».Context
open AtiyahSutcliffe

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex. -/
/-- Each positive-radius ball in Euclidean three-space contains an injective
    configuration of 69 points whose Atiyah polynomials are linearly dependent.
    Positive similarities preserve the ray lift used in the root statement. -/
theorem Opn.atiyah_singular_sixty_nine_point_configurations_in_every_open_ball :
    ∀ (c : AtiyahSutcliffe.Point) (ε : ℝ), 0 < ε → ∃ x : Fin 69 → AtiyahSutcliffe.Point,
      Function.Injective x ∧ (∀ i, x i ∈ Metric.ball c ε) ∧
      ¬ LinearIndependent ℂ (AtiyahSutcliffe.pointPolynomial x) := by
  sorry
