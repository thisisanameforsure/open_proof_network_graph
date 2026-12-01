import Mathlib
import Defs.Local
open AtiyahSutcliffe

theorem witness : ∃ (_c : AtiyahSutcliffe.Point) (ε : ℝ), 0 < ε := ⟨0, 1, zero_lt_one⟩
