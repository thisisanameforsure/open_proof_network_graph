/-
Copyright 2025 The Formal Conjectures Authors.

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

/-! Ported mechanically from `FormalConjectures/OEIS/231201.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Sum of two numbers with prime conditions

Number of ways to write $n = x+y$, for $x,y > 0$ such that $2^x + y$ is prime.

Zhi-Wei Sun has offered a \$1000 prize for the first proof.

*References:*
- [A231201](https://oeis.org/A231201)
- Zhi-Wei Sun, "Table of n, a(n) for n = 1..10000",
  "Write n = k + m with 2^k + m prime", a message to Number Theory List, Nov. 16, 2013,
  "On a^n+ bn modulo m", arXiv:1312.1166 [math.NT], 2013-2014,
  "Problems on combinatorial properties of primes", arXiv:1402.6641 [math.NT], 2014-2015.
-/

section

namespace OeisA231201

/-- The predicate that `n` can be written as $x + y$ with $x,y >0$ such that
$2^x + y$ is prime -/
def A (n : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (2^x + y).Prime

end OeisA231201
