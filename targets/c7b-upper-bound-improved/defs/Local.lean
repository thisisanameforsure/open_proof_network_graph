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
import Defs.ProblemOptimizationConstants7a

/-! Ported mechanically from `FormalConjectures/OptimizationConstants/7b.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Tao's Optimization Constant 7b / The Irrationality Measure of $\Gamma(1/4)$

*References:*
- [Tao's Optimization Constant 7b](https://teorth.github.io/optimizationproblems/constants/7b.html)
- [D1842] Dirichlet, L. G. P., *Verallgemeinerung eines Satzes aus der Lehre von den
  Kettenbrüchen nebst einigen Anwendungen auf die Theorie der Zahlen*. Sitzungsberichte der
  Preussischen Akademie der Wissenschaften (1842), 93–95.
- [C1976] Chudnovsky, G. V., *Algebraic independence of constants connected with the exponential
  and the elliptic functions*. Dokl. Akad. Nauk Ukrain. SSR Ser. A 1976, no. 8, 698–701.
- [Bru2002] Bruiltet, S., [*D'une mesure d'approximation simultanée à une mesure
  d'irrationalité :
  le cas de $\Gamma(1/4)$ et $\Gamma(1/3)$*](https://doi.org/10.4064/aa104-3-3).
  Acta Arith. **104** (2002), 243–281.
-/

section

namespace Constant7b

open ENNReal

/-- **Tao's Optimization Constant 7b / The irrationality measure of $\Gamma(1/4)$**. -/

noncomputable def C7b : ℝ≥0∞ :=
  Constant7a.irrationalityExponent (Real.Gamma (1 / 4))

end Constant7b
