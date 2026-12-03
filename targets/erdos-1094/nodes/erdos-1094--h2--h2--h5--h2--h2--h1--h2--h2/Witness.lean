import Mathlib

open scoped Nat

theorem witness : ∃ (q : ℕ), (2 : ℕ) ≤ q := ⟨2, le_rfl⟩
