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

/-! Ported mechanically from `FormalConjectures/OEIS/1599.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Ore's harmonic numbers

A001599 lists the positive integers whose positive divisors have an integral harmonic mean.
Equivalently, $n$ belongs to the sequence when
$\sigma_1(n) \mid n\sigma_0(n)$, where $\sigma_1(n)$ is the sum of the divisors of $n$ and
$\sigma_0(n)$ is their number.

*References:*
- [A001599](https://oeis.org/A001599)
-/

section

namespace OeisA1599

open scoped ArithmeticFunction.sigma

/-- A positive integer $n$ belongs to A001599 when
$\sigma_1(n) \mid n\sigma_0(n)$. -/
def A (n : ℕ) : Prop :=
  0 < n ∧ σ 1 n ∣ n * σ 0 n

end OeisA1599
