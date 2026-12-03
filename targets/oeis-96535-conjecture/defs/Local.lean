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
import Defs.AnalysisSpecialFunctionsAdditiveCharacter

/-! Ported mechanically from `FormalConjectures/OEIS/96535.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Recurrence $a(n) = (a(n-1) + a(n-2)) \pmod n$

$a(0) = a(1) = 1$; $a(n) = (a(n-1) + a(n-2)) \pmod n$.

*References:*
- [A096535](https://oeis.org/A096535)-/

section

namespace OeisA96535

/-- Recurrence $a(n) = (a(n-1) + a(n-2)) \pmod n$. -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => (a (n + 1) + a n) % (n + 2)

end OeisA96535
