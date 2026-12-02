open SimpleGraph Filter
open Classical
open Erdos667

/-! Non-vacuity witness (D-4 step 7): the statement opens with binders that carry no
hypothesis, so the expected witness type is their closure over `True`, inhabited by
`default`. -/

theorem witness : ∃ (p : ℕ), True := ⟨default, trivial⟩
