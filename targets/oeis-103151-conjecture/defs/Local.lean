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
import Defs.CombinatoricsAPBasic

/-! Ported mechanically from `FormalConjectures/OEIS/103151.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Number of decompositions of $2n+1$ into $2p+q$, where $p$ and $q$ are both odd primes

*References:*
- [A103151](https://oeis.org/A103151)
-/

section

namespace OeisA103151

/--
The primary defining sequence `a`.
`a n` is the number of decompositions of `2n+1` into `2p+q`, where `p` and `q` are both odd primes.
-/
def a (n : ℕ) : ℕ :=
  -- We count the number of odd primes $p$ that satisfy the constraints.
  -- The range $p \le n$ is sufficient, as larger $p$ would make $q \le 1$, which is not prime.
  Finset.card (Finset.filter (fun p : ℕ =>
    -- p must be an odd prime.
    p.Prime ∧
    p ≠ 2 ∧
    -- Ensure the expression for $q$ is positive, so Nat subtraction is well-defined for prime $q$.
    2 * p < 2 * n + 1 ∧
    -- q = 2n+1 - 2p must be prime (and is automatically odd).
    Nat.Prime (2 * n + 1 - 2 * p)
  ) (Finset.range (n + 1)))

end OeisA103151
