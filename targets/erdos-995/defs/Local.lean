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
import Defs.NumberTheoryLacunary

/-! Ported mechanically from `FormalConjectures/ErdosProblems/995.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Erdős Problem 995

*References:*
- [erdosproblems.com/995](https://www.erdosproblems.com/995)
- [Er49] Erdős, P., On the strong law of large numbers, Trans. Amer. Math. Soc. (1949),
  329-334.

Let $n_1 < n_2 < \cdots$ be a lacunary sequence of integers and $f \in L^2([0,1])$ with
$\int_0^1 f = 0$. Estimate the growth of
$$S_N(\alpha) = \sum_{k \le N} f(\{\alpha n_k\})$$
for almost all $\alpha$, where $\{\cdot\}$ denotes the fractional part. In particular, is it
true that $S_N(\alpha) = o\!\left(N \sqrt{\log\log N}\right)$ for almost all $\alpha$?

Erdős [Er49] constructed a lacunary sequence and a mean-zero $f \in L^2([0,1])$ for which, for
every $\varepsilon > 0$, $\limsup_N S_N(\alpha) / (N (\log\log N)^{1/2 - \varepsilon}) = \infty$
for almost all $\alpha$, and believed this lower bound to be close to the truth.

The mean-zero hypothesis $\int_0^1 f = 0$ is the natural normalisation: otherwise the sum has a
linear main term coming from the average of $f$.
-/

section

open MeasureTheory Filter Asymptotics Set

namespace Erdos995

/-- The partial sum $S_N(\alpha) = \sum_{k < N} f(\{\alpha n_k\})$. -/
noncomputable def partialSum (n : ℕ → ℕ) (f : ℝ → ℝ) (α : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, f (Int.fract (α * (n k : ℝ)))

end Erdos995
