import Mathlib
import Defs.ListColouring
import Defs.ChoiceNumber
import Defs.CompleteMultipartite
import Nodes.«variant-04caad57».Context

/-! Theorem 1.1 of N. Alon, "Choice numbers of graphs: a probabilistic approach" (Combin.
Probab. Comput. 1 (1992), 107–114), the paper's main theorem: there are positive constants
`c₁` and `c₂` such that for all `m ≥ 2` and `r ≥ 2` the choice number of the complete
`r`-partite graph `K_{m*r}` with `m` vertices in each class lies between `c₁ r log m` and
`c₂ r log m`. "`ch ≥ x`" is written "every `k` for which the graph is `k`-choosable has
`x ≤ k`", and "`ch ≤ x`" is written "the graph is `k`-choosable for some `k ≤ x`", so no
infimum appears. The logarithm is the natural one. It stands beside the root of Erdős problem
753: the root uses only the upper bound (Proposition 2.1). -/

theorem Opn.alon_theorem_1_1 :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ m r : ℕ, 2 ≤ m → 2 ≤ r →
      (∀ k : ℕ, Opn.IsChoosable (Opn.completeMultipartite m r) k →
        c₁ * (r : ℝ) * Real.log (m : ℝ) ≤ (k : ℝ)) ∧
      (∃ k : ℕ, Opn.IsChoosable (Opn.completeMultipartite m r) k ∧
        (k : ℝ) ≤ c₂ * (r : ℝ) * Real.log (m : ℝ)) := by
  sorry
