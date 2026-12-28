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

/-! Ported mechanically from `FormalConjectures/OEIS/5132.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Recamán's sequence

Start with $a(0)=0$. At step $n>0$, subtract $n$ from the preceding term when the result is
nonnegative and has not appeared earlier; otherwise add $n$.

*References:*
- [OEIS A005132](https://oeis.org/A005132)
-/

section

namespace OeisA5132

/--
Choose the next Recamán value from a finite history and a step size: use the positive unseen
subtraction candidate when possible, and the addition candidate otherwise.
-/
def nextTerm (previous : List ℕ) (step : ℕ) : ℕ :=
  let current := previous.getLastD 0
  if step < current ∧ current - step ∉ previous then current - step else current + step

/-- The complete list $[a(0),\ldots,a(n)]$ of Recamán values through index $n$. -/
def sequencePrefix : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
      let previous := sequencePrefix n
      previous ++ [nextTerm previous (n + 1)]

/-- Recamán's sequence value at index $n$, read from the end of its complete finite prefix. -/
def a (n : ℕ) : ℕ :=
  (sequencePrefix n).getLastD 0

end OeisA5132
