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

/-! Ported mechanically from `FormalConjectures/OEIS/190969.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Linear recurrence $a(n) = 5a(n-1) - 8a(n-2)$ with $a(0)=0, a(1)=1$

The sequence $a(n)$ satisfies the linear recurrence relation $a(n) = 5a(n-1) - 8a(n-2)$
with initial values $a(0) = 0$ and $a(1) = 1$.

*References:*
- [A190969](https://oeis.org/A190969)
- [Conjectures involving primes and quadratic forms](https://arxiv.org/abs/1211.1588)
  by *Zhi-Wei Sun*, arXiv:1211.1588 (2012)
-/

section

namespace OeisA190969

/--
The sequence defined by $a(0) = 0$, $a(1) = 1$, and $a(n+2) = 5a(n+1) - 8a(n)$.
-/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 5 * a (n + 1) - 8 * a n

/--
The modular sum $S(p) = \sum_{k=0}^{p-1} \frac{a(4k) \binom{2k}{k}^3}{(-4096)^k}$ evaluated in
$\mathbb{Z}/p^m\mathbb{Z}$.
-/
def sMod (p m : ℕ) : ZMod (p ^ m) :=
  ∑ k ∈ Finset.range p,
    (a (4 * k) : ZMod (p ^ m)) * ((2 * k).choose k : ZMod (p ^ m)) ^ 3 *
      ((-4096 : ZMod (p ^ m)) ^ k)⁻¹

end OeisA190969
