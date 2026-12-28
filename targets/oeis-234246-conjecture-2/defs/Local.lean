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

/-! Ported mechanically from `FormalConjectures/OEIS/234246.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Number of integers $0 < k < n$ such that $k \phi(n - k) + 1$ is a square

Let $\phi$ denote Euler's totient function. The sequence $a(n)$ counts the integers $0 < k < n$
such that $k \phi(n - k) + 1$ is a square.

*References:*
- [A234246](https://oeis.org/A234246)
-/

section

namespace OeisA234246

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/--
Number of integers $0 < k < n$ such that $k \phi(n - k) + 1$ is a square,
where $\phi$ is Euler's totient function.
-/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Ico 1 n,
    let m := k * (n - k).totient + 1
    if ∃ r ≤ m, r * r = m then 1 else 0

end OeisA234246
