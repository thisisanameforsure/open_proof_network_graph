open Complex Filter Real
open scoped Asymptotics Nat
open RiemannZetaMoments

/-! Non-vacuity witness (D-4 step 7): the statement opens with binders that carry no
hypothesis, so the expected witness type is their closure over `True`, inhabited by
`default`. -/

theorem witness : ∃ (k : ℕ), True := ⟨default, trivial⟩
