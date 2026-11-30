import Mathlib
import Defs.ListColouring
import Defs.ChoiceNumber
import Defs.CompleteMultipartite
import Nodes.«spec-f32e48f6».Context

/-! Proposition 3.1 of N. Alon, "Choice numbers of graphs: a probabilistic approach" (Combin.
Probab. Comput. 1 (1992), 107–114), the lower bound of Theorem 1.1: there is a positive
constant `d` such that for all `m ≥ 1` and `r ≥ 2` the choice number of the complete
`r`-partite graph `K_{m*r}` with `m` vertices in each class is greater than `d r log m`.
"`ch > x`" is written "every `k` for which the graph is `k`-choosable has `x < k`", so no
infimum appears. The logarithm is the natural one. The paper says "for all integers `m`"; the
statement starts at `m = 1`, since with `m = 0` the graph has no vertices. -/

theorem Opn.alon_proposition_3_1 :
    ∃ d : ℝ, 0 < d ∧ ∀ m r : ℕ, 1 ≤ m → 2 ≤ r →
      ∀ k : ℕ, Opn.IsChoosable (Opn.completeMultipartite m r) k →
        d * (r : ℝ) * Real.log (m : ℝ) < (k : ℝ) := by
  sorry
