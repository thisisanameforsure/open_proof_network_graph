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

/-! Ported mechanically from `FormalConjectures/OEIS/187759.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Number of ways to write $n = x + y$ ($0 < x < y < n$) with $6x \pm 1$ and $6y \pm 1$ prime

The sequence $a(n)$ counts the number of ways to write $n = x + y$ with $0 < x < y < n$ such that
$6x - 1$, $6x + 1$, $6y - 1$, and $6y + 1$ are all prime numbers.

*References:*
- [A187759](https://oeis.org/A187759)
- [Conjectures involving primes and quadratic forms](https://arxiv.org/abs/1211.1588)
  by *Zhi-Wei Sun*, arXiv:1211.1588 (2012)
-/

section

namespace OeisA187759

/--
The number of ways to write $n = x + y$ ($0 < x < y < n$) with $6x - 1$, $6x + 1$, $6y - 1$,
and $6y + 1$ all prime.
-/
def a (n : ℕ) : ℕ :=
  ∑ x ∈ Finset.Icc 1 ((n - 1) / 2),
    let y := n - x
    if Nat.Prime (6 * x - 1) ∧ Nat.Prime (6 * x + 1) ∧
       Nat.Prime (6 * y - 1) ∧ Nat.Prime (6 * y + 1)
    then 1 else 0

end OeisA187759
