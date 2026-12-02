open Nat Filter Finset
open scoped Asymptotics Topology
open Erdos400

/-! Non-vacuity witness (D-4 step 7): k = 2 meets the bound. -/

theorem witness : ∃ (k : ℕ), k ≥ (2 : ℕ) := ⟨2, le_rfl⟩
