open Nat Finset
open scoped ArithmeticFunction.sigma
open OeisA245212

/-! Non-vacuity witness (D-4 step 7): n = 1. -/

theorem witness : ∃ (n : ℕ), 0 < n := ⟨1, Nat.one_pos⟩
