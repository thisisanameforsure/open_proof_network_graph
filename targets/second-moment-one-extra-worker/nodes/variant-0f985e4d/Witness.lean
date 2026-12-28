import Mathlib
import Defs.CombinatoricsStableMarriageUnbalanced
open Filter
open StableMarriage.Unbalanced
open scoped Topology

theorem witness : ∃ C : ℝ, 0 ≤ C := ⟨0, le_rfl⟩
