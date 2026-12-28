import Mathlib

open Filter

theorem witness : ∃ rate : ℕ → ℕ, Tendsto rate atTop atTop :=
  ⟨id, tendsto_id⟩
