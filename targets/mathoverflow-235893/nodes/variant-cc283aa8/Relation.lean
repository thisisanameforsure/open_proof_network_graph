-- relation: refutes
import Mathlib
import Defs.Local
open Mathoverflow235893
open scoped EuclideanGeometry

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex. -/
theorem relation :
    (∃ (f : (ℝ × ℝ) ≃ (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ), IsConnectedMap f ∧
      Continuous γ ∧ Function.Injective γ ∧ IsCompact (γ '' Set.Icc 0 1) ∧
      IsConnected (γ '' Set.Icc 0 1) ∧ ¬ IsConnected (f ⁻¹' (γ '' Set.Icc 0 1))) → ¬ (∀ n > 1, ∀ (f : ℝ^n ≃ ℝ^n), IsConnectedMap f → IsConnectedMap f.symm) := by
  rintro ⟨f, γ, hf, _, _, _, hT, hbad⟩ h
  let e : (ℝ^2) ≃ₜ (ℝ × ℝ) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans Homeomorph.finTwoArrow
  let F := e.toEquiv.trans (f.trans e.symm.toEquiv)
  have hF : IsConnectedMap F := by
    intro s hs
    have h1 := hs.image e e.continuous.continuousOn
    have h2 := (hf h1).image e.symm e.symm.continuous.continuousOn
    change IsConnected ((fun x => e.symm (f (e x))) '' s)
    simpa only [Set.image_image] using h2
  have hinv := h 2 (by decide) F hF
  have h1 := hT.image e.symm e.symm.continuous.continuousOn
  have h2 := (hinv h1).image e e.continuous.continuousOn
  apply hbad
  rw [← Equiv.image_symm_eq_preimage]
  simpa [Set.image_image, F] using h2
