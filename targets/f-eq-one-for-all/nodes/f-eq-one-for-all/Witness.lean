open Filter Topology Fintype
open scoped ENNReal Pointwise
open Green40

/-! Non-vacuity witness (D-4 step 7): r = 0 (the only leading binder carries no hypothesis). -/

theorem witness : ∃ (r : ℕ), True :=
  ⟨0, trivial⟩
