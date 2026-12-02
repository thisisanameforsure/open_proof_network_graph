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
import Defs.CombinatoricsSimpleGraphClique
import Defs.CombinatoricsSimpleGraphColoringVertex

/-! Ported mechanically from `FormalConjectures/ErdosProblems/1160.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Erdős Problem 1160

*References:*
- [erdosproblems.com/1160](https://www.erdosproblems.com/1160)
- [Va99] Various, *Some of Paul's favorite problems*. Booklet produced for the conference
  "Paul Erdős and his mathematics", Budapest, July 1999 (1999).
- [BNV07] Blackburn, S. R., Neumann, P. M. and Venkataraman, G., *Enumeration of finite groups*.
  Cambridge Tracts in Mathematics 173, Cambridge University Press (2007), xii+281.
- [Pa03] Pantelidakis, I., *On the Number of Non-isomorphic Groups of the Same Order*. DPhil
  thesis, University of Oxford (2003).
-/

section

open Filter

namespace Erdos1160

/-- $g(n)$, the number of groups of order $n$ up to isomorphism: the number of isomorphism
classes of finite groups $G$ with $\lvert G\rvert = n$.

The groups are the objects of `FiniteGrp.{0}`, the category of finite groups in the lowest
universe. Every finite group is isomorphic to one of them. Two objects are in the same class if
`Nonempty (G ≅ H)` (`CategoryTheory.isIsomorphicSetoid`). We take the image of
`{G | Nat.card G = n}` in the quotient by this relation and count it with `Set.ncard`.

For $n\geq 1$ the number of classes is finite, because a group of order $n$ is determined up to
isomorphism by a multiplication table on `Fin n`. So `Set.ncard` is the true count and not the
junk value $0$ of an infinite set. For $n=0$ the set is empty (a group has an identity), so
$g(0)=0$. -/
noncomputable def g (n : ℕ) : ℕ :=
  (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}).ncard

end Erdos1160
