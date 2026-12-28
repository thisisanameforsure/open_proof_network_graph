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

/-! Ported mechanically from `FormalConjectures/OEIS/69191.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the definitions of the problem file `FormalConjectures.OEIS.«69191»`, without the conjectures it states. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Determinant of prime sum indicator matrix

Determinant of the $n \times n$ matrix with $(i,j)$-entry ($1 \le i, j \le n$) equal to $1$
if $i + j$ is prime, and $0$ otherwise.

*References:*
- [A069191](https://oeis.org/A069191)
-/

section

namespace OeisA69191

open Matrix

/-- The $n \times n$ matrix $M(n)$ with $(i,j)$-entry ($1 \le i, j \le n$) equal to $1$
if $i + j$ is prime, and $0$ otherwise. -/
def primeMatrix (R : Type*) [Zero R] [One R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  fun i j => if Nat.Prime (i.val + j.val + 2) then 1 else 0

/-- Determinant of the $n \times n$ matrix with $(i,j)$-entry ($1 \le i, j \le n$) equal to $1$
if $i + j$ is prime, and $0$ otherwise. -/
def a (n : ℕ) : ℤ :=
  (primeMatrix ℤ n).det

end OeisA69191
