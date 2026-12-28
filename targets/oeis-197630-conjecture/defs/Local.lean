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

/-! Ported mechanically from `FormalConjectures/OEIS/197630.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Lerch quotients of odd primes

The Lerch quotient of an odd prime $p$ is given by
$$L_p = \frac{\left(\sum_{k=1}^{p-1} q_p(k)\right) - w_p}{p}$$
where $q_p(k) = (k^{p-1}-1)/p$ is the Fermat quotient and $w_p = ((p-1)!+1)/p$ is the Wilson
quotient. For $n > 1$, $a(n)$ is the Lerch quotient of the $n$-th prime $p_n$.

*References:*
- [A197630](https://oeis.org/A197630)
-/

section

namespace OeisA197630

/-- The Fermat quotient $q_p(k) = (k^{p-1}-1)/p$. -/
def fermatQuotient (k p : ℕ) : ℤ :=
  ((k : ℤ) ^ (p - 1) - 1) / (p : ℤ)

/-- The Wilson quotient $w_p = ((p-1)!+1)/p$. -/
def wilsonQuotient (p : ℕ) : ℤ :=
  ((p - 1).factorial + 1 : ℤ) / (p : ℤ)

/-- The Lerch quotient of $p$:
$\frac{(\sum_{k=1}^{p-1} q_p(k)) - w_p}{p}$. -/
def lerchQuotient (p : ℕ) : ℕ :=
  let sumQ : ℤ := ∑ k ∈ Finset.Ico 1 p, fermatQuotient k p
  ((sumQ - wilsonQuotient p) / (p : ℤ)).natAbs

/-- Lerch quotients of odd primes: $a(n)$ is the Lerch quotient of the $n$-th prime $p_n$ for
$n > 1$, and $0$ for $n \le 1$. -/
noncomputable def a (n : ℕ) : ℕ :=
  if 1 < n then
    lerchQuotient (Nat.nth Nat.Prime (n - 1))
  else
    0

end OeisA197630
