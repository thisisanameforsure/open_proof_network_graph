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

/-! Ported mechanically from `FormalConjectures/OEIS/261876.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Refining Lagrange's four-square theorem with $(5x^2 + 7y^2 + 9z^2)yz$ a square

Number of ordered ways to write $n$ as $x^2 + y^2 + z^2 + w^2$ with $(5x^2 + 7y^2 + 9z^2)yz$
a square, where $x, y, z, w$ are nonnegative integers with $z > 0$.

*References:*
- [A261876](https://oeis.org/A261876)
- [Refining Lagrange's four-square theorem](https://arxiv.org/abs/1604.06723)
  by *Zhi-Wei Sun*, arXiv:1604.06723 (2016)
- [arXiv:2608.11941](https://arxiv.org/abs/2608.11941)
-/

section

namespace OeisA261876

/-- Whether a natural number $k$ is a perfect square. -/
def isSquare (k : ℕ) : Bool :=
  Nat.sqrt k ^ 2 == k

/--
Number of ordered ways to write $n$ as $x^2 + y^2 + z^2 + w^2$ with $(5x^2 + 7y^2 + 9z^2)yz$
a square, where $x, y, z, w$ are nonnegative integers with $z > 0$.
-/
def a (n : ℕ) : ℕ :=
  ∑ x ∈ Finset.range (n + 1),
    ∑ y ∈ Finset.range (n + 1),
      ∑ z ∈ Finset.Ico 1 (n + 1),
        ∑ w ∈ Finset.range (n + 1),
          if x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 == n &&
             isSquare ((5 * x ^ 2 + 7 * y ^ 2 + 9 * z ^ 2) * y * z) then
            1
          else 0

/-- The set of base integers $m$ for which $a(n) = 1$ when $n = 4^k m$. -/
def specialSet : Finset ℕ :=
  {1, 7, 23, 647, 863}

/-- The set of coefficient triples $(c_1, c_2, c_3)$ for part (ii) of the conjecture. -/
def triples : Finset (ℕ × ℕ × ℕ) :=
  {(1, 8, 20), (3, 5, 15), (6, 14, 4), (7, 29, 5), (18, 38, 18), (39, 81, 51), (42, 98, 14)}

end OeisA261876
