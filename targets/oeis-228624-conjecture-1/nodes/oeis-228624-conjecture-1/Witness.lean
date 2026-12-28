open Matrix
open OeisA228624

/-! Non-vacuity witness (D-4 step 7): n = 22 exceeds 21. -/

theorem witness : ∃ (n : ℕ), n > 21 := ⟨22, by decide⟩
