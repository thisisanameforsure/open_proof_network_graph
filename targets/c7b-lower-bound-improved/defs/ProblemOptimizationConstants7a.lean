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

/-! Ported mechanically from `FormalConjectures/OptimizationConstants/7a.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the definitions of the problem file `FormalConjectures.OptimizationConstants.«7a»`, without the conjectures it states. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Tao's Optimization Constant 7a / The Irrationality Measure of $\pi$

*References:*
- [Tao's Optimization Constant 7a](https://teorth.github.io/optimizationproblems/constants/7a.html)
- [D1842] Dirichlet, L. G. P., *Verallgemeinerung eines Satzes aus der Lehre von den
  Kettenbrüchen nebst einigen Anwendungen auf die Theorie der Zahlen*. Sitzungsberichte der
  Preussischen Akademie der Wissenschaften (1842), 93–95.
- [M1953] Mahler, K., *On the approximation of $\pi$*. Nederl. Akad. Wetensch. Proc. Ser. A
  **56** = Indag. Math. **15** (1953), 30–42.
- [R1955] Roth, K. F., [*Rational approximations to algebraic
  numbers*](https://doi.org/10.1112/S0025579300000644). Mathematika **2** (1955), 1–20.
- [RV1993] Rhin, G. and Viola, C., [*On the irrationality measure of
  $\zeta(2)$*](https://doi.org/10.5802/aif.1322). Ann. Inst. Fourier **43** (1993), 85–109.
- [ZZ2020] Zeilberger, D. and Zudilin, W., *The irrationality measure of $\pi$ is at most
  $7.103205334137\ldots$*. Moscow J. Comb. Number Theory **9** (2020), 407–419.
  [arXiv:1912.06345](https://arxiv.org/abs/1912.06345)
- [OAI2026] OpenAI, [*The irrationality exponent of $\pi$ is
  2*](https://github.com/openai/math/blob/main/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026/paper.pdf),
  2026.
-/

section

namespace Constant7a

open Real ENNReal Set NNReal

/-- The irrationality exponent of a real number. -/
noncomputable def irrationalityExponent (x : ℝ) : ℝ≥0∞ :=
  sSup ((↑) '' {p : ℝ≥0 | LiouvilleWith p x})

/-- **Tao's Optimization Constant 7a / The irrationality measure of $\pi$**. -/

noncomputable def C7a : ℝ≥0∞ := irrationalityExponent π

end Constant7a
