open Nat
open OeisA357513

/-! Non-vacuity witness (D-4 step 7): m = 0; the binder carries no hypothesis. -/

theorem witness : ∃ (m : ℕ), True := ⟨0, trivial⟩
