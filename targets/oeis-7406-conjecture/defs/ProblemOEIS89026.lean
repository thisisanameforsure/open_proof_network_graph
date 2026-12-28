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

/-! Ported mechanically from `FormalConjectures/OEIS/89026.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the definitions of the problem file `FormalConjectures.OEIS.«89026»`, without the conjectures it states. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# $a(n) = n$ if $n$ is prime, otherwise $a(n) = 1$

*References:*
- [A089026](https://oeis.org/A089026)
-/

section

namespace OeisA89026

/-- $a(n) = n$ if $n$ is a prime, otherwise $a(n) = 1$. -/
def a (n : ℕ) : ℕ :=
  if n.Prime then n else 1

end OeisA89026
