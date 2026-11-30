import Mathlib
import Defs.ListColouring
import Defs.ChoiceNumber
import Defs.CompleteMultipartite
import Nodes.«variant-3475cf1e».Context

open Filter Topology

/-! Corollary 1.3 of N. Alon, "Choice numbers of graphs: a probabilistic approach" (Combin.
Probab. Comput. 1 (1992), 107–114): there is a constant `c` such that almost every graph on
`n` labelled vertices has choice number at most `c · n · log log n / log n`. The random graph
`G(n, 1/2)` is the uniform distribution on the graphs with vertex set `Fin n`, so "the
probability tends to 1" is written "the proportion of such graphs tends to 1"; the proportion
is a count of graphs divided by the number of all graphs on `Fin n`. "`ch(G) ≤ x`" is written
"`G` is `k`-choosable for some `k ≤ x`". The logarithms are natural. It stands beside the root
of Erdős problem 753, which does not use it. -/

theorem Opn.alon_corollary_1_3 :
    ∃ c : ℝ, 0 < c ∧
      Tendsto
        (fun n : ℕ =>
          (({G : SimpleGraph (Fin n) | ∃ k : ℕ, Opn.IsChoosable G k ∧
              (k : ℝ) ≤ c * (n : ℝ) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))}.ncard : ℝ))
            / (Nat.card (SimpleGraph (Fin n)) : ℝ))
        atTop (𝓝 1) := by
  sorry
