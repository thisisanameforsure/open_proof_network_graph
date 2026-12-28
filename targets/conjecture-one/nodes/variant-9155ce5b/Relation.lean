-- relation: refutes
import Mathlib
import Defs.Local
open AtiyahSutcliffe

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex. -/
theorem relation :
    (∀ (c : AtiyahSutcliffe.Point) (ε : ℝ), 0 < ε → ∃ x : Fin 69 → AtiyahSutcliffe.Point,
      Function.Injective x ∧ (∀ i, x i ∈ Metric.ball c ε) ∧
      ¬ LinearIndependent ℂ (AtiyahSutcliffe.pointPolynomial x)) → ¬ (∀ {n : ℕ} (x : Fin n → AtiyahSutcliffe.Point), Function.Injective x →
      LinearIndependent ℂ (AtiyahSutcliffe.pointPolynomial x)) := by
  intro obstructions h
  obtain ⟨x, hx, _, hsing⟩ := obstructions 0 1 zero_lt_one
  exact hsing (h x hx)
