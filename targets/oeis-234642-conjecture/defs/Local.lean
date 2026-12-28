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
import Defs.CombinatoricsSimpleGraphClique
import Defs.CombinatoricsSimpleGraphColoringVertex

/-! Ported mechanically from `FormalConjectures/OEIS/234642.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Smallest $x$ such that $x \bmod \phi(x) = n$, or $0$ if no such $x$ exists

For $n \ge 0$, $a(n)$ is the smallest positive integer $x$ such that $x \bmod \phi(x) = n$, or $0$
if no such $x$ exists, where $\phi$ is Euler's totient function.

*References:*
- [A234642](https://oeis.org/A234642)
-/

section

namespace OeisA234642

/--
The predicate that $x > 0$ satisfies $x \bmod \phi(x) = n$.
-/
def ModTotientEq (n x : ℕ) : Prop :=
  0 < x.totient ∧ x % x.totient = n

instance (n x : ℕ) : Decidable (ModTotientEq n x) :=
  inferInstanceAs (Decidable (0 < x.totient ∧ x % x.totient = n))

/--
Smallest $x$ such that $x \bmod \phi(x) = n$, or $0$ if no such $x$ exists.
-/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {x : ℕ | ModTotientEq n x}

end OeisA234642
