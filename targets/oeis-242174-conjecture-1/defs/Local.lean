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
import Defs.CombinatoricsStableMarriage

/-! Ported mechanically from `FormalConjectures/OEIS/242174.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Least primitive prime divisor of the Franel numbers of order $4$

Let $f_r(n) = \sum_{k=0}^n \binom{n}{k}^r$ be the Franel number of order $r$. The sequence
$a(n)$ is the least prime divisor of $f_4(n)$ (A005260) that does not divide any previous
term $f_4(k)$ with $1 \le k < n$, or $1$ if no such prime divisor exists.

*References:*
- [A242174](https://oeis.org/A242174)
-/

section

namespace OeisA242174

open Finset

/-- The Franel number of order $r$: $f_r(n) = \sum_{k=0}^n \binom{n}{k}^r$. -/
def franel (r n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), n.choose k ^ r

/-- Least prime divisor of $f_r(n)$ that does not divide $f_r(k)$ for any $1 \le k < n$,
or $1$ if no such prime divisor exists. -/
def primitivePrimeDivisorFranel (r n : ℕ) : ℕ :=
  let b := franel r
  ((b n).primeFactorsList.filter fun p =>
    (List.range' 1 (n - 1)).all fun k => !(p ∣ b k)).head?.getD 1

/-- Least prime divisor of $A005260(n) = \sum_{k=0}^n \binom{n}{k}^4$ that does not divide any
previous term $A005260(k)$ ($1 \le k < n$), or $1$ if no such prime divisor exists. -/
def a (n : ℕ) : ℕ :=
  primitivePrimeDivisorFranel 4 n

end OeisA242174
