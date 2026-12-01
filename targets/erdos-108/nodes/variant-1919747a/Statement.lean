import Mathlib
import Nodes.«variant-1919747a».Context

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex. -/
/-- Finite triangle-free graphs have arbitrarily high chromatic number even when
    every subgraph of girth at least five admits a proper four-coloring. -/
theorem Opn.erdos_108_triangle_free_finite_obstructions :
    ∀ f : ℕ, ∃ (V : Type u) (_ : Finite V) (_ : Nonempty V) (G : SimpleGraph V),
      (∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj c a → False) ∧
      (f : ℕ∞) ≤ G.chromaticNumber ∧
      ∀ H : G.Subgraph, 5 ≤ H.coe.girth → H.coe.Colorable 4 := by
  sorry
