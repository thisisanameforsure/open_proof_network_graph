/-
Copyright 2025 The Formal Conjectures Authors.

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

/-! Ported mechanically from `FormalConjectures/Wikipedia/Conway99Graph.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Conway's 99-graph problem

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Conway%27s_99-graph_problem)
-/

section

namespace Conway99Graph

-- TODO(firsching): Consider using SimpleGraph.IsSRGWith to formulate the conjecture.

open SimpleGraph

variable {V : Type} {G : SimpleGraph V}

variable [Fintype V]

variable [DecidableEq V]
/--
Each two non-adjacent vertices have exactly two common neighbors.
-/
def NonEdgesAreDiagonals (G : SimpleGraph V) : Prop :=
   Pairwise fun i j => ¬ G.Adj i j → (G.neighborSet i ∩ G.neighborSet j).ncard = 2

/--
The box product of two triangles is an example with 9 vertices satisfying the condition.
(This graph is the complement of the one described in https://vimeo.com/109815595
and it is also isomorphic to it and to the Paley graph and the graph of the
3-3 duoprism)
-/
abbrev Conway9 := completeGraph (Fin 3) □ completeGraph (Fin 3)

end Conway99Graph
