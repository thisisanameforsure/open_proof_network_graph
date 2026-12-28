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
import Defs.AlgebraOrderGroupPointwiseInterval
import Defs.AlgebraWeylAlgebra
import Defs.AnalysisSpecialFunctionsAdditiveCharacter
import Defs.CombinatoricsSimpleGraphClique
import Defs.CombinatoricsSimpleGraphColoringVertex
import Defs.DataSetDensity
import Defs.DataSetInterval
import Defs.FieldTheoryMilnorKTheory
import Defs.GroupTheoryRationalClasses
import Defs.OrderIntervalFinsetBasic
import Defs.OrderIntervalFinsetNat

/-! Ported mechanically from `FormalConjectures/OEIS/2.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Density of ones in the Kolakoski sequence

The Kolakoski sequence is the self-describing sequence of ones and twos whose terms are the
lengths of its successive runs. Its official indexing begins with $a(1) = 1$; here it is extended
by $a(0) = 0$.

*References:*
- [A000002](https://oeis.org/A000002)
- E. S. Kupin and E. S. Rowland,
  ["Bounds on the frequency of 1 in the Kolakoski word"](https://arxiv.org/abs/0809.2776),
  arXiv:0809.2776 [math.CO] (2008).
-/

section

namespace OeisA2

/--
`wordPrefix n` is the finite Kolakoski word after expanding `n` runs beyond the seed `[1, 2, 2]`.
At stage $n$, position $n+2$ supplies the next run length, and the emitted symbol is $1$ for
even $n$ and $2$ for odd $n$.
-/
def wordPrefix : ℕ → List ℕ
  | 0 => [1, 2, 2]
  | n + 1 =>
      let xs := wordPrefix n
      let runLength := if xs.getD (n + 2) 1 = 2 then 2 else 1
      let nextSymbol := if n % 2 = 0 then 1 else 2
      xs ++ List.replicate runLength nextSymbol

/-- The Kolakoski sequence, using its official one-based indexing and extended by `a 0 = 0`. -/
def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => (wordPrefix n).getD n 0

end OeisA2
