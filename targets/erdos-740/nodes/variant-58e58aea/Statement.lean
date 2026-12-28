import Mathlib
import Defs.CombinatoricsSimpleGraphColoringVertex
import Nodes.«variant-58e58aea».Context

open scoped Cardinal

theorem Opn.erdos_740_triangle_free_obstruction :
    ∃ (V : Type*) (G : SimpleGraph V),
      ℵ₀ < G.chromaticCardinal ∧
        ∀ H : G.Subgraph,
          (∀ a b c : H.verts, H.coe.Adj a b → H.coe.Adj b c → H.coe.Adj a c → False) →
          H.coe.chromaticCardinal ≤ ℵ₀ := by
  sorry
