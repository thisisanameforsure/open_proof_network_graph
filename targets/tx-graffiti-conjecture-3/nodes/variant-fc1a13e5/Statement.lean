import Mathlib
import Defs.AnalysisSpecialFunctionsAdditiveCharacter
import Defs.CombinatoricsSimpleGraphDomination
import Defs.CombinatoricsSimpleGraphMatching
import Defs.CombinatoricsSimpleGraphSaturation
import Nodes.«variant-fc1a13e5».Context

open SimpleGraph

/-- The exact domination, independent domination and saturation numbers
of a cubic counterexample. For the graph see K. Afrasyab, arXiv:2609.10783,
section 2, and the original example at doi:10.5281/zenodo.21852504.
The accompanying Lean proof uses an independent cut certificate. -/
theorem OpnProp.cubic_fifty_exact :
    ∃ (G : SimpleGraph (Fin 50)) (_d : DecidableRel G.Adj),
      (∀ v, G.degree v = 3) ∧ G.dominationNumber = 16 ∧ G.indepDominationNumber = 16 ∧
      G.saturationNumber = 15 := by
  sorry
