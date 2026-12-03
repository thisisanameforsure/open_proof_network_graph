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

/-! Ported mechanically from `FormalConjectures/OEIS/157237.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Representations as $p + 2^x + 11 \cdot 2^y$ with $p \equiv 1 \pmod 6$

Number of ways to write the $n$-th positive odd integer in the form $p + 2^x + 11 \cdot 2^y$
with $p$ a prime congruent to $1 \bmod 6$ and $x, y$ positive integers.
$$a(n) = \left|\left\{(p, x, y) : p + 2^x + 11 \cdot 2^y = 2n - 1 \text{ with } p \text{ prime},
p \equiv 1 \pmod 6, x, y \in \mathbb{Z}^+\right\}\right|.$$

*References:*
- [A157237](https://oeis.org/A157237)
- Z.-W. Sun, "Mixed sums of primes and other terms", arXiv preprint
  [arXiv:0901.3075](https://arxiv.org/abs/0901.3075) [math.NT], 2009.-/

section

namespace OeisA157237

/-- Number of representations of $2n - 1$ as $p + 2^x + 11 \cdot 2^y$ with $p \equiv 1 \pmod 6$. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let N := 2 * n - 1
    ∑ x ∈ Finset.Icc 1 N,
    ∑ y ∈ Finset.Icc 1 N,
      if 2 ^ x + 11 * 2 ^ y < N ∧
         (N - (2 ^ x + 11 * 2 ^ y)).Prime ∧
         (N - (2 ^ x + 11 * 2 ^ y)) % 6 = 1 then 1 else 0

end OeisA157237
