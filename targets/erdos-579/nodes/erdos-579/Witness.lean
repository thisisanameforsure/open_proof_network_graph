open Filter SimpleGraph
open scoped Classical
open scoped Classical
open Erdos579

/-! Non-vacuity witness (D-4 step 7): delta = 1 is positive. -/

theorem witness : ∃ (δ : ℝ), 0 < δ := ⟨1, by norm_num⟩
