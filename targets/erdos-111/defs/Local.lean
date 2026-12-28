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
import Defs.CombinatoricsHypergraphBasic
import Defs.CombinatoricsHypergraphFinite
import Defs.CombinatoricsHypergraphUniform
import Defs.CombinatoricsSetFamilyPropertyB
import Defs.CombinatoricsSimpleGraphClique
import Defs.CombinatoricsSimpleGraphColoringVertex
import Defs.CombinatoricsSimpleGraphDegrees

/-! Ported mechanically from `FormalConjectures/ErdosProblems/111.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Erdős Problem 111

*References:*
- [erdosproblems.com/111](https://www.erdosproblems.com/111)
- [Er81] Erdős, P., On the combinatorial problems which I would most like to see solved. (1981)
- [EHS82] Erdős, P., Hajnal, A., and Szemerédi, E., On almost bipartite large chromatic graphs.
  Theory and practice of combinatorics (1982), 117–123.
- [Er87] Erdős, P., Some problems on finite and infinite graphs. (1987)
- [Er90] Erdős, P., Some of my favourite unsolved problems. (1990)
- [Er97d] Erdős, P., Some recent problems and results in graph theory. (1997)
- [Er97f] Erdős, P., Some unsolved problems. (1997)

See also Erdős Problem [74].

## Formalization notes

- **`bipartiteDistance G`**: the minimum number of edges to delete from a (finite) simple graph $G$
  to make it bipartite. Defined as the infimum over all spanning subgraphs $H \leq G$ with
  `H.IsBipartite` of the number of edges in `G.edgeSet \ H.edgeSet`.

- **`hG G n`**: for a graph $G$ on vertex type $V$, `hG G n` is the supremum over all sets $S$ of
  vertices of cardinality $n$ of `bipartiteDistance (G.induce S)`. This matches the problem's
  formulation: "any subgraph of $G$ on $n$ vertices can be made bipartite after deleting at most
  $h_G(n)$ edges."
-/

section

open Filter Asymptotics Cardinal SimpleGraph Set

namespace Erdos111

/-- The **bipartite distance** of a finite simple graph `G`: the minimum number of edges
that must be deleted from `G` to make it bipartite.

Formally, this is the infimum of `Set.ncard (G.edgeSet \ H.edgeSet)` over all spanning
subgraphs `H ≤ G` (as relations on the same vertex set) such that `H` is bipartite. -/
noncomputable def bipartiteDistance {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
    Set.ncard (G.edgeSet \ H.edgeSet) = k}

/-- The function $h_G(n)$: for a graph $G$ on vertex type $V$, `hG G n` is the supremum over
all sets $S \subseteq V$ with $|S| = n$ of the bipartite distance of the induced subgraph on $S$.

This captures the problem's notion: "any subgraph of $G$ on $n$ vertices can be made bipartite
after deleting at most $h_G(n)$ edges." -/
noncomputable def hG {V : Type*} (G : SimpleGraph V) (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Set V, S.ncard = n ∧ bipartiteDistance (G.induce S) = k}

/- ## Main open problem -/

/- ## Variants and known partial results -/

end Erdos111
