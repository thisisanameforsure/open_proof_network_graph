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
import Defs.NumberTheoryPolygonalNumber

/-! Ported mechanically from `FormalConjectures/OEIS/262403.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Additive decompositions of $\pi(T(n))$

Number of ways to write $\pi(T(n)) = \pi(T(k)) + \pi(T(m))$ with $1 < k < m < n$,
where $T(x) = \frac{x(x+1)}{2}$ is the $x$-th triangular number and $\pi(x)$ is the number of
primes not exceeding $x$.

*References:*
- [A262403](https://oeis.org/A262403)
- [Problems on combinatorial properties of primes](https://arxiv.org/abs/1402.6641)
  by *Zhi-Wei Sun*, arXiv:1402.6641 (2014)
-/

section

namespace OeisA262403

/-- The number of primes not exceeding the $x$-th triangular number $\frac{x(x+1)}{2}$. -/
def primeCountTriangular (x : ℕ) : ℕ :=
  Nat.primeCounting (Nat.triangular x)

/--
Number of ways to write $\pi(T(n)) = \pi(T(k)) + \pi(T(m))$ with $1 < k < m < n$.
-/
def a (n : ℕ) : ℕ :=
  let target := primeCountTriangular n
  ∑ k ∈ Finset.Icc 2 (n - 2),
    ((Finset.Icc (k + 1) (n - 1)).filter (fun m =>
      target = primeCountTriangular k + primeCountTriangular m)).card

/-- The set of exceptional integers $n > 4$ for which $a(n) = 1$. -/
def singletons : Finset ℕ :=
  {5, 6, 7, 10, 12, 32, 38, 445, 727}

end OeisA262403
