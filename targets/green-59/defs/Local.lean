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

/-! Ported mechanically from `FormalConjectures/GreensOpenProblems/59.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Ben Green's Open Problem 59

*References:*
- [Gr24] [Green, Ben. "100 open problems." (2024).](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.59)
- [Er82] Erdős, P., *Some new problems and results in number theory*. Number theory (Mysore,
  1981), Lecture Notes in Math. 938, Springer (1982), 50--74.
- [Ba89] Balog, A., *On additive representation of integers*. Acta Math. Hungar. 54 (1989),
  297--301.
- [NS08] Naccache, D. and Shparlinski, I. E., *Divisibility, smoothness and cryptographic
  applications*. [arXiv:0810.2067](https://arxiv.org/abs/0810.2067) (2008).
- [DVA21] Dimitrov, V., Vigneri, L. and Attias, V., *Fast generation of RSA keys using smooth
  integers*. IEEE Trans. Comput. (2021).
  [arXiv:1912.11546](https://arxiv.org/abs/1912.11546)
-/

section

open Filter

namespace Green59

/--
`IsSmooth y m` says that every prime factor of `m` is at most `y`.

The numbers $0$ and $1$ have no prime factors (`Nat.primeFactors`), so they are `y`-smooth for
every `y`.
-/
def IsSmooth (y : ℝ) (m : ℕ) : Prop :=
  ∀ p ∈ m.primeFactors, (p : ℝ) ≤ y

end Green59
