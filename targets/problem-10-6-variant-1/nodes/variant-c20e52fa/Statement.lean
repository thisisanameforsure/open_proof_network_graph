import Mathlib
import Nodes.«variant-c20e52fa».Context

open Filter

/-- For every rate tending to infinity there is an increasing sequence of
positive integers that is dense modulo one after multiplication by any
irrational, with consecutive ratios eventually at least `1 + 1 / rate n`.
The inequality is stated after multiplication by `rate n * m n`. -/
theorem Opn.bugeaud_arbitrary_diverging_rate :
    ∀ rate : ℕ → ℕ, Tendsto rate atTop atTop →
      ∃ m : ℕ → ℕ, StrictMono m ∧ (∀ n, 0 < m n) ∧
        (∀ᶠ n in atTop, (rate n + 1) * m n ≤ rate n * m (n + 1)) ∧
        ∀ ξ : ℝ, Irrational ξ →
          Dense (Set.range fun n => (↑(ξ * m n) : AddCircle (1 : ℝ))) := by
  sorry
