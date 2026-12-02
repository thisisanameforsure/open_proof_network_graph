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

/-! Ported mechanically from `FormalConjectures/OEIS/249609.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Smallest $m \in [1, n]$ such that $\binom{n}{m}$ is evil

The sequence $a(n)$ is the smallest $m$ with $1 \le m \le n$ such that $\binom{n}{m}$ is an evil
number (A001969, having an even number of $1$s in its binary expansion), or $0$ if no such $m$
exists.

*References:*
- [A249609](https://oeis.org/A249609)
-/

section

namespace OeisA249609

open Nat List

/-- Boolean check for whether a natural number is evil (even number of set bits in base $2$). -/
def isEvil (k : ℕ) : Bool :=
  (Nat.digits 2 k).count 1 % 2 == 0

/-- Smallest $1 \le m \le n$ such that $\binom{n}{m}$ is evil,
or $0$ if no such $m$ exists. -/
def a (n : ℕ) : ℕ :=
  ((List.range' 1 n).find? fun m => isEvil (n.choose m)).getD 0

end OeisA249609
