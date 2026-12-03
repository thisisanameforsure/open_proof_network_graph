import Mathlib
import Nodes.«spec-e9e04a42».Context

/-- The first integer of the finite prime-gap range for Erdős 849 already determines the largest possible integer coefficient in the relative gap inequality. -/
theorem Opn.erdos849_first_gap_coefficient (c : ℕ) :
    (∃ p : ℕ, Nat.Prime p ∧ 2010760 < p ∧ c * p < (c + 1) * 2010760) ↔ c ≤ 16617 := by
  sorry
