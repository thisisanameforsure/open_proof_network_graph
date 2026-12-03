open Filter
open Erdos382

/-! Non-vacuity witness (D-4 step 7): ε = 1. -/

theorem witness : ∃ (ε : ℝ), ε > (0 : ℝ) :=
  ⟨1, by norm_num⟩
