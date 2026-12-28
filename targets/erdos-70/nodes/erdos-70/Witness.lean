open Cardinal Ordinal
open scoped Cardinal
open Erdos70

/-! Non-vacuity witness (D-4 step 7): β = 0 (countable) and n = 2. -/

theorem witness : ∃ (β : Ordinal.{0}) (n : ℕ), β.card ≤ ℵ₀ ∧ 2 ≤ n := ⟨0, 2, by simp, le_rfl⟩
