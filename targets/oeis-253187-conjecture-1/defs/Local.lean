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
import Defs.AlgebraWeylAlgebra
import Defs.AnalysisSpecialFunctionsAdditiveCharacter
import Defs.CombinatoricsSimpleGraphClique
import Defs.CombinatoricsSimpleGraphColoringVertex
import Defs.FieldTheoryMilnorKTheory
import Defs.GroupTheoryRationalClasses
import Defs.NumberTheoryPolygonalNumber

/-! Ported mechanically from `FormalConjectures/OEIS/253187.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Representations of $n$ as the sum of two pentagonal and a generalized decagonal number

The sequence $a(n)$ counts the number of ordered ways to write $n$ as the sum of a pentagonal
number $\frac{x(3x-1)}{2}$ ($x \ge 0$), a second pentagonal number $\frac{y(3y+1)}{2}$ ($y \ge 0$),
and a generalized decagonal number $m(4m-3)$ ($m \in \mathbb{Z}$).

*References:*
- [A253187](https://oeis.org/A253187)
-/

section

namespace OeisA253187

open Nat Finset

/-- Returns $1$ if $r$ is a generalized decagonal number $m(4m-3)$ for some $m \in \mathbb{Z}$
(equivalently, $16r + 9$ is a perfect square), and $0$ otherwise. -/
def countGeneralizedDecagonalIndex (r : ℕ) : ℕ :=
  if Nat.sqrt (16 * r + 9) * Nat.sqrt (16 * r + 9) = 16 * r + 9 then 1 else 0

/-- Number of ordered ways to write $n$ as the sum of a pentagonal
number, a second pentagonal number, and a generalized decagonal number. -/
def a (n : ℕ) : ℕ :=
  ∑ x ∈ range (n + 1), ∑ y ∈ range (n + 1),
    let sumPent := Nat.polygonalNumber 5 x + Nat.generalizedPolygonalNumber 5 (-(y : ℤ))
    if sumPent ≤ n then
      countGeneralizedDecagonalIndex (n - sumPent)
    else
      0

/-- The set of pairs $(k, m)$ appearing in Sun's universal sum conjecture. -/
def cPairs : Set (ℕ × ℕ) :=
  {(5, 7), (5, 9), (5, 13), (6, 5), (6, 7), (7, 5)}

end OeisA253187
