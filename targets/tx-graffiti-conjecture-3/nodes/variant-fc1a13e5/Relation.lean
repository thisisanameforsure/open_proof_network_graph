-- relation: refutes
import Mathlib
import Defs.AnalysisSpecialFunctionsAdditiveCharacter
import Defs.CombinatoricsSimpleGraphDomination
import Defs.CombinatoricsSimpleGraphMatching
import Defs.CombinatoricsSimpleGraphSaturation

open SimpleGraph

theorem relation :
    (∃ (G : SimpleGraph (Fin 50)) (_d : DecidableRel G.Adj),
      (∀ v, G.degree v = 3) ∧ G.dominationNumber = 16 ∧ G.indepDominationNumber = 16 ∧
      G.saturationNumber = 15) →
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
       (r : ℕ) (_hReg : ∀ v, G.degree v = r) (_hr : 1 ≤ r),
       G.indepDominationNumber ≤ G.saturationNumber) := by
  rintro ⟨G, d, hreg, _, hi, hs⟩ h
  have hle := h (Fin 50) G 3 hreg (by decide)
  omega
