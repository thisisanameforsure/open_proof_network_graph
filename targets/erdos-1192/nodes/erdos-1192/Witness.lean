open Nat Filter Finset Set
open scoped Asymptotics BigOperators
open scoped Classical
open Erdos1192

/-! Non-vacuity witness (D-4 step 7): r = 2. -/

theorem witness : ∃ r, r ≥ 2 := ⟨2, le_refl _⟩
