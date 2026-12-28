import Mathlib
import Defs.Local
import Nodes.«variant-c1434a4d».Context
open Erdos1111

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex. -/
/-- For every k there is a finite triangle-free graph of chromatic number k+1.
Deleting any vertex leaves a k-colorable graph. For every anticomplete pair of vertex
sets at least one of the two induced subgraphs admits a six-coloring. -/
theorem Opn.erdos_1111_vertex_critical_triangle_free_counterexamples :
    ∀ k : ℕ, ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), G.CliqueFree 3 ∧
      G.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) ∧
      (∀ a : V, (G.induce ({a} : Set V)ᶜ).Colorable k) ∧
      ∀ A B : Set V, Erdos1111.Anticomplete G A B →
        (G.induce A).Colorable 6 ∨ (G.induce B).Colorable 6 := by
  sorry
