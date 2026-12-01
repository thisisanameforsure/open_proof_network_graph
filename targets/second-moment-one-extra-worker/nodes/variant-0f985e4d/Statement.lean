import Mathlib
import Defs.CombinatoricsStableMarriageUnbalanced
import Nodes.«variant-0f985e4d».Context
open Filter
open StableMarriage.Unbalanced
open scoped Topology

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex. -/
/-- With one extra worker and n = 16 P^4 firms, the second moment eventually
    dominates each fixed multiple of the square of the mean as P tends to infinity.
    The centered second moment also has the stated explicit logarithmic lower bound. -/
theorem Opn.stable_matching_variance_lower_bound_on_quartic_sizes :
    ∀ C : ℝ, 0 ≤ C → ∀ᶠ P : ℕ in atTop,
      let n := 16 * P ^ 4
      let μ := expectedNumStableMatchings n (n + 1)
      let m := secondMomentNumStableMatchings n (n + 1)
      C * μ ^ 2 < m ∧ Real.exp (-75) * (n : ℝ) ^ 2 / (230400 * Real.log n) ≤ m - μ ^ 2 := by
  sorry
