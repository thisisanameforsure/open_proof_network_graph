open scoped Nat
open OeisA108569

/-! Non-vacuity witness (D-4 step 7): n = 1 is positive. -/

theorem witness : ∃ (n : ℕ), (0 : ℕ) < n := ⟨1, by decide⟩
