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

/-! Ported mechanically from `FormalConjectures/OEIS/110475.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Number of symbols '*' and '^' to write the canonical prime factorization of n

The canonical prime factorization is $n = p_1^{e_1} p_2^{e_2} \cdots p_k^{e_k}$.
The written form is $p_1^{\wedge} e_1 * p_2^{\wedge} e_2 * \cdots * p_k^{\wedge} e_k$,
where the $\wedge$ appears only if $e_i > 1$.
$a(n) = (\text{number of distinct prime factors}) - 1 +$
$(\text{number of distinct prime factors with exponent } > 1)$.

*References:*
- [A110475](https://oeis.org/A110475)
-/

section

namespace OeisA110475

/--
The primary defining sequence `a`.
$a(n)$ is the number of symbols '*' and '^' to write the canonical prime factorization of $n$.
-/
noncomputable def a (n : ℕ) : ℕ :=
  let f := Nat.factorization n
  let s := f.support
  let numDistinctPrimes := s.card
  let numAsterisks := numDistinctPrimes - 1
  let numCarets := (s.filter fun p => f p > 1).card
  numAsterisks + numCarets

/-- The set of exceptional integers. -/
def exceptionalSet : Finset ℕ :=
  {1, 2, 3, 4, 5, 6, 7, 9, 11}

end OeisA110475
