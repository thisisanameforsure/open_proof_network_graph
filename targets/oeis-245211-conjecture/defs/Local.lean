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

/-! Ported mechanically from `FormalConjectures/OEIS/245211.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Sum of $d \cdot \tau(d)$ over proper divisors $d$ of $n$

The sequence $a(n)$ is the sum of $d \cdot \tau(d)$ over all proper divisors $d < n$ of $n$,
where $\tau(d)$ is the number of divisors of $d$:
$$a(n) = \sum_{d \mid n, d < n} d \cdot \tau(d)$$

*References:*
- [A245211](https://oeis.org/A245211)
-/

section

namespace OeisA245211

open Finset

/-- Sum over all proper divisors $d$ of $n$ of $d \cdot \tau(d)$, where $\tau(d)$ is the
number of divisors of $d$. -/
def a (n : ℕ) : ℕ :=
  ∑ d ∈ n.properDivisors, d * d.divisors.card

end OeisA245211
