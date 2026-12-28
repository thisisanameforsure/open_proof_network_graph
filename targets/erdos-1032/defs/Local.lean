/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib
import Defs.AlgebraWeylAlgebra
import Defs.AnalysisSpecialFunctionsAdditiveCharacter
import Defs.CombinatoricsSimpleGraphClique
import Defs.CombinatoricsSimpleGraphColoringVertex
import Defs.FieldTheoryMilnorKTheory
import Defs.GroupTheoryRationalClasses

/-! Ported mechanically from `FormalConjectures/ErdosProblems/1032.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Erdős Problem 1032

*References:*
- [erdosproblems.com/1032](https://www.erdosproblems.com/1032)
- [Er93] Erdős, P., *Some of my favorite solved and unsolved problems in graph theory*.
  Quaestiones Math. 16 (1993), 333-350.
- [Va99] Various, *Some of Paul's favorite problems*. Booklet produced for the conference
  "Paul Erdős and his mathematics", Budapest, July 1999 (1999).
- [Di52] Dirac, G. A., *A property of $4$-chromatic graphs and some remarks on critical graphs*.
  J. London Math. Soc. 27 (1952), 85-92.
- [Si72] Simonovits, M., *On colour-critical graphs*. Studia Sci. Math. Hungar. 7 (1972), 67-81.
- [To72] Toft, B., *Two theorems on critical $4$-chromatic graphs*. Studia Sci. Math. Hungar. 7
  (1972), 83-89.
- [Ma15] Markström, K. (ed.), *Problem collection from the IML programme: Graphs, Hypergraphs,
  and Computing*. [arXiv:1511.00270](https://arxiv.org/abs/1511.00270) (2015). Problem 5.1
  (M. Simonovits).

See also [erdosproblems.com/917](https://www.erdosproblems.com/917) and
[erdosproblems.com/944](https://www.erdosproblems.com/944).
-/

section

open Filter

namespace Erdos1032

/-- A graph `G` is `k`-critical if it has chromatic number `k` and every proper subgraph has
chromatic number less than `k`. For a finite graph a proper subgraph misses a vertex or an edge, so
this holds iff `G.IsCritical k` (deleting any vertex lowers the chromatic number) and deleting any
edge lowers the chromatic number.

The definition on the problem page uses only the edge condition. This would allow isolated
vertices, but a minimum degree $\geq cn$ with $c > 0$ excludes them, so the two notions agree in
the statements below. -/
def IsKCritical {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.IsCritical k ∧ ∀ e ∈ G.edgeSet, G.IsCriticalEdge e

end Erdos1032
