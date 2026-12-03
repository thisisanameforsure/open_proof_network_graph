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
import Defs.ProblemOEIS69191

/-! Ported mechanically from `FormalConjectures/OEIS/228552.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Square root of the absolute value of the determinant of the prime sum indicator matrix

Square root of the absolute value of $\det(M_n)$, where $M_n$ is the $n \times n$ matrix with
$(i,j)$-entry ($1 \le i, j \le n$) equal to $1$ if $i + j$ is prime, and $0$ otherwise.

*References:*
- [A228552](https://oeis.org/A228552)
-/

section

namespace OeisA228552

/-- Square root of the absolute value of the determinant of the $n \times n$ matrix with
$(i,j)$-entry ($1 \le i, j \le n$) equal to $1$ if $i + j$ is prime, and $0$ otherwise. -/
def a (n : ℕ) : ℕ :=
  (OeisA69191.a n).natAbs.sqrt

end OeisA228552
