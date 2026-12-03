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
import Defs.CombinatoricsAPBasic
import Defs.CombinatoricsSimpleGraphClique
import Defs.CombinatoricsSimpleGraphColoringVertex
import Defs.CombinatoricsSimpleGraphCycle
import Defs.FieldTheoryMilnorKTheory
import Defs.GroupTheoryRationalClasses

/-! Ported mechanically from `FormalConjectures/OEIS/87455.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Expansion of $(1 - x)/(1 - 2 x + 3 x^2)$

This sequence is the expansion of $(1 - x)/(1 - 2 x + 3 x^2)$ in powers of $x$.
It satisfies the linear recurrence relation $a(n) = 2 a(n-1) - 3 a(n-2)$ for $n \ge 2$,
with initial values $a(0)=1$ and $a(1)=1$.

*References:*
- [A087455](https://oeis.org/A087455)-/

section

namespace OeisA87455

/-- The primary defining sequence `a`, satisfying $a(n) = 2 a(n-1) - 3 a(n-2)$ for $n \ge 2$,
with initial values $a(0)=1$ and $a(1)=1$. -/
def a : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | n + 2 => 2 * a (n + 1) - 3 * a n

/-- The decimal significand of an integer `x`: the unique real number $S(x) \in [1, 10)$ such that
$|x| = S(x) \cdot 10^k$ for some integer $k$, with the convention $S(0) = 0$. -/
noncomputable def significand (x : ℤ) : ℝ :=
  (x.natAbs : ℝ) / 10 ^ ((Nat.digits 10 x.natAbs).length - 1)

/-- A sequence of integers satisfies Benford's law if, for every $t \in [1, 10)$, the asymptotic
relative frequency of terms whose decimal significand is at most $t$ equals $\log_{10} t$
(Berger-Hill). This is strictly stronger than the law for the leading digit alone. -/
def SatisfiesBenford (s : ℕ → ℤ) : Prop :=
  ∀ t ∈ Set.Ico (1 : ℝ) 10,
    Filter.Tendsto
      (fun N : ℕ =>
        ((Finset.range N).filter (fun n => significand (s n) ≤ t)).card / (N : ℝ))
      Filter.atTop
      (nhds (Real.logb 10 t))

end OeisA87455
