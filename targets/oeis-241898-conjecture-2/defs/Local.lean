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

/-! Ported mechanically from `FormalConjectures/OEIS/241898.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Largest smallest-base in a decomposition of $n$ into at most four squares

The sequence $a(n)$ is the largest integer $k$ such that $n = k^2 + \dots$ is a
decomposition of $n$ into a sum of at most four nondecreasing squares:
$$a(n) = \max \{k \ge 1 : \exists b_1, b_2, b_3 \in \{0\} \cup [k, n],
  k^2 + b_1^2 + b_2^2 + b_3^2 = n\}$$

*References:*
- [A241898](https://oeis.org/A241898)
-/

section

namespace OeisA241898

open Finset

/-- Predicate testing whether $k$ is the smallest base in a decomposition of $n$ into a sum
of at most four squares. -/
def isValidBase (n k : ℕ) : Bool :=
  let S := 0 :: List.range' k (n - k + 1)
  0 < k && S.any fun b1 => S.any fun b2 => S.any fun b3 =>
    k ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 == n

/-- Largest integer $k$ such that $n = k^2 + \dots$ is a decomposition of $n$ into a sum
of at most four nondecreasing squares. -/
def a (n : ℕ) : ℕ :=
  ((Icc 1 n).filter (fun k => isValidBase n k)).max.getD 0

end OeisA241898
