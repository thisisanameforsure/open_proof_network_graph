open Filter Finset SimpleGraph
open scoped Topology
open Classical
open Erdos80

/-! Non-vacuity witness (D-4 step 7): c = 1/4 lies in (0, 1/2). -/

theorem witness : ∃ (c : ℝ), 0 < c ∧ c < 1 / 2 := ⟨1 / 4, by norm_num, by norm_num⟩
