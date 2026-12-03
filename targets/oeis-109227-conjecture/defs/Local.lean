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
import Defs.FieldTheoryAbsoluteGaloisGroup
import Defs.FieldTheoryMilnorKTheory
import Defs.GroupTheoryRationalClasses

/-! Ported mechanically from `FormalConjectures/OEIS/109227.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Conjectures associated with A109227

Binary strings that have 1's where primes occur, 0's elsewhere and every term ends
with the $n$-th prime index.

Conjecture: $a(2)$ and $a(121)$ are primes. Are there any more?

*References:*
- [A109227](https://oeis.org/A109227)
-/

section

namespace OeisA109227

open Nat List

/--
The primary defining sequence `a`.
$a(n)$ is the natural number whose decimal digits are given by the binary string of length $p_n$
where the $k$-th digit is $1$ if $k$ is prime and $0$ otherwise, with leading zeros dropped.
-/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else
  let pN : ℕ := Nat.nth Nat.Prime (n - 1)
  let primeBitsFull : List ℕ := (range (pN + 1)).map (fun i =>
    if i.Prime then 1 else 0
  )
  let primeBitsTrimmed := primeBitsFull.dropWhile (· = 0)
  ofDigits 10 primeBitsTrimmed.reverse

end OeisA109227
