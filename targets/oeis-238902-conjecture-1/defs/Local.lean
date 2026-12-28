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
import Defs.CombinatoricsAPBasic

/-! Ported mechanically from `FormalConjectures/OEIS/238902.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Number of integers $0 < k \le n$ such that $\pi(\pi(k n))$ is a square

The sequence $a(n)$ counts the number of integers $k \in \{1, \dots, n\}$ such that
$\pi(\pi(k n))$ is a square, where $\pi(x)$ is the prime counting function:
$$a(n) = |\{0 < k \le n : \pi(\pi(k n)) \text{ is a square}\}|$$

*References:*
- [A238902](https://oeis.org/A238902)
- [Problems on combinatorial properties of primes](https://arxiv.org/abs/1402.6641)
  by *Zhi-Wei Sun* (2014)
-/

section

namespace OeisA238902

open Finset

/-- Number of integers $0 < k \le n$ such that $\pi(\pi(k n))$ is a square. -/
def a (n : ℕ) : ℕ :=
  ((Icc 1 n).filter fun k =>
    let m := Nat.primeCounting (Nat.primeCounting (k * n))
    m.sqrt ^ 2 = m).card

end OeisA238902
