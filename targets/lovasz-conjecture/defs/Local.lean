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
import Defs.AnalysisSpecialFunctionsAdditiveCharacter
import Defs.CombinatoricsSimpleGraphClique
import Defs.CombinatoricsSimpleGraphColoringVertex
import Defs.CombinatoricsSimpleGraphConnectivity
import Defs.CombinatoricsSimpleGraphInduced
import Defs.CombinatoricsSimpleGraphVertexDistance

/-! Ported mechanically from `FormalConjectures/Wikipedia/LovaszConjecture.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Lovász's conjecture on Hamiltonian paths in vertex-transitive graphs (1970)

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Lov%C3%A1sz_conjecture)
* [Lo70] Lovász, L. (1970). Problem 11, in *Combinatorial Structures and their Applications*
  (Proc. Calgary Internat. Conf. 1969), Gordon and Breach, p. 497.
* [Ba79] Babai, L. (1979). "Long cycles in vertex-transitive graphs." *J. Graph Theory* 3,
  pp. 301--304.
* [CHM14] Christofides, D., Hladký, J. and Máthé, A. (2014). "Hamilton cycles in dense
  vertex-transitive graphs." *J. Combin. Theory Ser. B* 109, pp. 34--72.
  [arXiv:1008.2193](https://arxiv.org/abs/1008.2193)
* [KM09] Kutnar, K. and Marušič, D. (2009). "Hamilton cycles and paths in vertex-transitive
  graphs — current directions." *Discrete Math.* 309, pp. 5491--5500.
-/

section

open SimpleGraph

namespace LovaszConjecture

variable {V : Type*}

/-- A graph is **vertex-transitive** if its automorphism group acts transitively on the
vertices: any vertex can be mapped to any other by a graph automorphism. -/
def IsVertexTransitive (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ φ : G ≃g G, φ u = v

/-- `G` has a **Hamiltonian path**: a walk visiting every vertex exactly once. -/
def HasHamiltonianPath [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian

end LovaszConjecture
