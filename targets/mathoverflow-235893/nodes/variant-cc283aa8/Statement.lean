import Mathlib
import Defs.Local
import Nodes.«variant-cc283aa8».Context
open Mathoverflow235893
open scoped EuclideanGeometry

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex. -/
/-- The planar bijection preserves all connected sets in the forward direction.
A continuously and injectively parameterized compact arc has disconnected preimage.
The construction follows Peter Lim's recurrent tube and the Left to Solve formalization. -/
theorem Opn.plane_connectedness_preserving_bijection_with_disconnected_arc_preimage :
    ∃ (f : (ℝ × ℝ) ≃ (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ), IsConnectedMap f ∧
      Continuous γ ∧ Function.Injective γ ∧ IsCompact (γ '' Set.Icc 0 1) ∧
      IsConnected (γ '' Set.Icc 0 1) ∧ ¬ IsConnected (f ⁻¹' (γ '' Set.Icc 0 1)) := by
  sorry
