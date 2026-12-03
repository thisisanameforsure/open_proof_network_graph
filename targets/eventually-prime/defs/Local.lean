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
import Defs.CombinatoricsSimpleGraphCycle
import Defs.DataNatMaxPrimeFac

/-! Ported mechanically from `FormalConjectures/OEIS/401006.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Decimal concatenation of a cofactor and the largest prime factor

For a composite positive integer $n$, let $p$ be its largest prime factor. The sequence value
$a(n)$ concatenates the decimal representations of $n/p$ and $p$, in that order. It fixes primes
and one, and is extended here by $a(0)=0$. OEIS A397122 records the prime reached by iterating
this map from each starting value, or $-1$ if no prime is reached.

*References:*
- [OEIS A401006](https://oeis.org/A401006)
- [OEIS A397122](https://oeis.org/A397122)
-/

section

namespace OeisA401006

/-- The number of decimal digits of a natural number, counting zero as one digit. -/
def decimalDigitCount (n : ℕ) : ℕ :=
  if n = 0 then 1 else (Nat.digits 10 n).length

/-- Append the decimal digits of `b` to those of `a`. -/
def decimalAppend (a b : ℕ) : ℕ :=
  a * 10 ^ decimalDigitCount b + b

/-- Zero, one, and primes are fixed; a composite number is replaced by its
cofactor after removing one largest prime factor, followed by that prime factor in decimal. -/
def a (n : ℕ) : ℕ :=
  if n ≤ 1 then n
  else if n.Prime then n
  else decimalAppend (n / n.maxPrimeFac) n.maxPrimeFac

/-- A starting value reaches a prime after finitely many iterations of $a$. -/
def ReachesPrime (n : ℕ) : Prop :=
  ∃ k : ℕ, ((a^[k]) n).Prime

end OeisA401006
