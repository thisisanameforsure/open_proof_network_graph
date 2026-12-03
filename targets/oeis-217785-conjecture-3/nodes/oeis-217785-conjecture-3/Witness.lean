open scoped Classical
open OeisA217785

/-! Non-vacuity witness (D-4 step 7): n = 1 satisfies 1 ≤ n. -/

theorem witness : ∃ (n : ℕ), 1 ≤ n := ⟨1, le_refl _⟩
