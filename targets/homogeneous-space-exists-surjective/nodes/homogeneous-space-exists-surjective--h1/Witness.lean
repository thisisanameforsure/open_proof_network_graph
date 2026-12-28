import Mathlib
import Defs.AnalysisSpecialFunctionsAdditiveCharacter
import Defs.TopologyHomogeneous
open TopologicalSpace Topology Filter Set
open scoped Cardinal


theorem witness : (∃ A : Type, True) := ⟨Unit, trivial⟩
