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
import Defs.NumberTheoryPolygonalNumber

/-! Ported mechanically from `FormalConjectures/OEIS/240088.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Ways of writing $n$ as an ordered sum of a triangular, square, and pentagonal number

The sequence $a(n)$ counts the number of tuples $(i, j, k) \in \mathbb{N}^3$ such that
$T_i + S_j + P_k = n$, where $T_i = i(i+1)/2$, $S_j = j^2$, and $P_k = k(3k-1)/2$:
$$a(n) = |\{(i, j, k) \in \mathbb{N}^3 : i(i+1)/2 + j^2 + k(3k-1)/2 = n\}|$$

*References:*
- [A240088](https://oeis.org/A240088)
- [On universal sums of polygonal numbers](https://doi.org/10.1007/s11425-015-4994-4)
  by *Zhi-Wei Sun*, Sci. China Math. **58** (2015), 1367–1396.
-/

section

namespace OeisA240088

open Finset

/-- Number of ways of writing $n$ as an ordered sum of a triangular number, a square,
and a pentagonal number. -/
def a (n : ℕ) : ℕ :=
  ∑ i ∈ range (n + 2), ∑ j ∈ range (n + 2), ∑ k ∈ range (n + 2),
    if Nat.triangular i + j ^ 2 + Nat.polygonalNumber 5 k = n then 1 else 0

end OeisA240088
