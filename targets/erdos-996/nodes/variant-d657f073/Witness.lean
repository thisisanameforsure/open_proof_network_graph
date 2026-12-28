import Mathlib
import Defs.Local
import Defs.NumberTheoryLacunary
open MeasureTheory AddCircle Filter Topology Asymptotics Finset Real
open Erdos996

theorem witness : ∃ C : ℝ, 0 < C := ⟨1, zero_lt_one⟩
