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
import Defs.CombinatoricsAPBasic
import Defs.CombinatoricsSimpleGraphClique
import Defs.CombinatoricsSimpleGraphColoringVertex
import Defs.FieldTheoryMilnorKTheory
import Defs.GroupTheoryRationalClasses

/-! Ported mechanically from `FormalConjectures/OEIS/238568.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Number of positive integers $k < n$ such that $n^2 - \pi(k n)$ is prime

The sequence $a(n)$ counts the number of positive integers $k < n$ such that
$n^2 - \pi(k n)$ is prime, where $\pi(x)$ is the prime counting function:
$$a(n) = |\{0 < k < n : n^2 - \pi(k n) \text{ is prime}\}|$$

*References:*
- [A238568](https://oeis.org/A238568)
- [Problems on combinatorial properties of primes](https://arxiv.org/abs/1402.6641)
  by *Zhi-Wei Sun* (2014)
-/

section

namespace OeisA238568

open Finset

/-- Number of positive integers $k < n$ such that $n^2 - \pi(k n)$ is prime. -/
def a (n : ℕ) : ℕ :=
  ((Ico 1 n).filter fun k => Nat.Prime (n ^ 2 - Nat.primeCounting (k * n))).card

end OeisA238568
