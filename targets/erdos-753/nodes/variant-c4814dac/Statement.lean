import Mathlib
import Defs.ListColouring
import Defs.CompleteMultipartite
import Nodes.«variant-c4814dac».Context

/-! The two remarks of the Introduction of N. Alon, "Choice numbers of graphs: a probabilistic
approach" (Combin. Probab. Comput. 1 (1992), 107–114), on the extreme cases of `K_{m*r}`.
With one class (`r = 1`) the graph has no edges and its choice number is 1; with classes of one
vertex (`m = 1`) it is the complete graph on `r` vertices and its choice number is `r`.
"`ch = x`" is written "`x`-choosable, and `k`-choosable for no `k < x`", so no infimum appears.
The first part needs `1 ≤ m`: with no vertices the graph is `0`-choosable. The second part
holds for every `r`, `r = 0` included. These stand beside the root of Erdős problem 753, which
does not use them. -/

theorem Opn.alon_introduction_remarks :
    (∀ m : ℕ, 1 ≤ m → Opn.IsChoosable (Opn.completeMultipartite m 1) 1 ∧
      ¬ Opn.IsChoosable (Opn.completeMultipartite m 1) 0) ∧
    (∀ r : ℕ, Opn.IsChoosable (Opn.completeMultipartite 1 r) r ∧
      ∀ k : ℕ, k < r → ¬ Opn.IsChoosable (Opn.completeMultipartite 1 r) k) := by
  sorry
