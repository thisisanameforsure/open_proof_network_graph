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

/-! Ported mechanically from `FormalConjectures/OEIS/229969.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Ways to write $n = x + y + z$ with six linear and quadratic forms prime

Number of ways to write $n = x + y + z$ with $0 < x \le y \le z$ such that all the six numbers
$2x-1, 2y-1, 2z-1, 2xy-1, 2xz-1, 2yz-1$ are prime.

*References:*
- [A229969](https://oeis.org/A229969)
-/

section

namespace OeisA229969

/-- Number of ways to write $n = x + y + z$ with $0 < x \le y \le z$ such that all the six numbers
$2x-1, 2y-1, 2z-1, 2xy-1, 2xz-1, 2yz-1$ are prime. -/
def a (n : ℕ) : ℕ :=
  ∑ x ∈ Finset.Icc 1 (n / 3),
    ∑ y ∈ Finset.Icc x ((n - x) / 2),
      let z := n - x - y
      if (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
         (2 * x * y - 1).Prime ∧ (2 * x * z - 1).Prime ∧ (2 * y * z - 1).Prime
      then 1 else 0

end OeisA229969
