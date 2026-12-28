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

/-! Ported mechanically from `FormalConjectures/OEIS/195441.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Denominator of $B_{n+1}(x) - B_{n+1}$

The sequence $a(n)$ is the least common multiple of the denominators of the coefficients of the
polynomial $B_{n+1}(x) - B_{n+1}$, where $B_m(x) = \sum_{k=0}^m \binom{m}{k} B_{m-k} x^k$ is the
$m$-th Bernoulli polynomial and $B_m$ is the $m$-th Bernoulli number.

*References:*
- [A195441](https://oeis.org/A195441)
- [Finiteness of Bernoulli polynomials](https://arxiv.org/abs/2310.01325)
  by *Bernd C. Kellner*, J. Integer Seq. 27 (2024)
-/

section

namespace OeisA195441

/--
The least common multiple of the denominators of the coefficients of $B_{n+1}(x) - B_{n+1}$.
Since $B_{n+1}(x) - B_{n+1} = \sum_{k=1}^{n+1} \binom{n+1}{k} B_{n+1-k} x^k$, this is the least
common multiple of the denominators of $\binom{n+1}{k} B_{n+1-k}$ for $1 \le k \le n + 1$.
-/
def a (n : ℕ) : ℕ :=
  let N := n + 1
  (Finset.Icc 1 N).lcm fun k => (((N.choose k : ℚ) * bernoulli (N - k)).den)

end OeisA195441
