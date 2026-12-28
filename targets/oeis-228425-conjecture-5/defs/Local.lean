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
import Defs.NumberTheoryPolygonalNumber

/-! Ported mechanically from `FormalConjectures/OEIS/228425.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Partitions of $n$ into $x + y$ with $x(x+1)/2 + y^2$ prime

Number of ways to write $n = x + y$ ($x, y > 0$) with $x(x+1)/2 + y^2$ prime.

*References:*
- [A228425](https://oeis.org/A228425)
-/

section

namespace OeisA228425

/-- Number of ways to write $n = x + y$ ($x, y > 0$) with $x(x+1)/2 + y^2$ prime. -/
def a (n : ℕ) : ℕ :=
  (Finset.Ico 1 n).filter (fun x : ℕ =>
    let y := n - x
    Nat.Prime (x * (x + 1) / 2 + y ^ 2)
  ) |>.card

/-- The set of pairs $(k, m)$ with $2 < k \le 10$ and $k < m \le 100$ conjectured by Zhi-Wei Sun
to satisfy the property that any $n > 1$ can be written as $x + y$ ($x, y > 0$) with
$p_k(x) + p_m(y)$ prime. -/
def sunPolygonalPairs : Finset (ℕ × ℕ) :=
  {(3, 4), (3, 6), (3, 28), (3, 46), (3, 52), (3, 82), (3, 88),
   (4, 7), (4, 15), (4, 25), (4, 27), (4, 37), (4, 43), (4, 63), (4, 67), (4, 97),
   (6, 25), (6, 43), (6, 73),
   (7, 10), (7, 18), (7, 100),
   (10, 15), (10, 19), (10, 27), (10, 37), (10, 55), (10, 75), (10, 79), (10, 87), (10, 99)}

end OeisA228425
