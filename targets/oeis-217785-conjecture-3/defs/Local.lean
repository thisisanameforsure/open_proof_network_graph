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
import Defs.FieldTheoryAbsoluteGaloisGroup

/-! Ported mechanically from `FormalConjectures/OEIS/217785.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Smallest integer $s > n$ such that $1 + 2s + 3s^2 + \dots + n s^{n-1}$ is prime

For $n \ge 2$, $a(n)$ is the smallest integer $s > n$ such that the sum
$P_n(s) = \sum_{k=0}^{n-1} (k+1) s^k$ is a prime number.

*References:*
- [A217785](https://oeis.org/A217785)
-/

section

namespace OeisA217785

/-- `polyP n s` is the sum $\sum_{k=0}^{n-1} (k+1) s^k$. -/
def polyP (n s : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, (k + 1) * s ^ k

open scoped Classical in
/-- Smallest integer $s > n$ such that `polyP n s` is prime,
or `none` if no such $s$ exists. -/
noncomputable def a (n : ℕ) : Option ℕ :=
  if ∃ s : ℕ, n < s ∧ Nat.Prime (polyP n s) then
    some (sInf {s : ℕ | n < s ∧ Nat.Prime (polyP n s)})
  else
    none

/-- The polynomial $s_n(x) = \sum_{k=0}^n (k+1) x^k$ over $\mathbb{Z}[x]$. -/
noncomputable def polyS (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (k + 1 : ℤ) * Polynomial.X ^ k

end OeisA217785
