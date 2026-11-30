import Mathlib
import Nodes.«variant-ab8d0495».Context

/-- A fixed prime sieve leaves infinitely many nontrivial Fibonacci values. -/
theorem Opn.fib_values_avoid_any_fixed_prime_sieve :
    ∀ B : ℕ, {v : ℕ | (∃ n : ℕ, Nat.fib n = v) ∧ 1 < v ∧
      ∀ q : ℕ, q.Prime → q ≤ B → ¬q ∣ v}.Infinite := by
  sorry
