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

/-! Ported mechanically from `FormalConjectures/OEIS/215926.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Smallest deficient multiplier for non-deficiency

For $n \ge 2$, $a(n)$ is the smallest deficient number $k$ such that the product $k \cdot n$ is
non-deficient (i.e., perfect or abundant).

*References:*
- [A215926](https://oeis.org/A215926)
-/

section

namespace OeisA215926

/-- Smallest deficient number $k$ such that $k \cdot n$ is non-deficient (perfect or abundant). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | k.Deficient ∧ ((k * n).Perfect ∨ (k * n).Abundant)}

/-- The smallest prime strictly greater than $2^m$ ([A014210](https://oeis.org/A014210)). -/
noncomputable def nextPrimeTwoPow (m : ℕ) : ℕ :=
  sInf {p : ℕ | 2 ^ m < p ∧ p.Prime}

end OeisA215926
