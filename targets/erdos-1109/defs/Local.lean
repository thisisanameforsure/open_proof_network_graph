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
import Defs.AnalysisAsymptoticsBasic
import Defs.CombinatoricsAPBasic

/-! Ported mechanically from `FormalConjectures/ErdosProblems/1109.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Erdős Problem 1109

*References:*
- [erdosproblems.com/1109](https://www.erdosproblems.com/1109)
- [ErSa87] P. Erdős and A. Sárközy, *On divisibility properties of integers of the form
  $a+a'$*, Acta Math. Hungar. (1987), 117--122.
- [Gy01] Katalin Gyarmati, *On divisibility properties of integers of the form $ab+1$*,
  Period. Math. Hungar. (2001), 71--79.
- [Ko04] S. V. Konyagin, *Problems of the set of square-free numbers*,
  Izv. Ross. Akad. Nauk Ser. Mat. (2004), 63--90.
- [Sa92c] G. N. Sárközy, *On a problem of P. Erdős*, Acta Math. Hungar.
  (1992), 271--282.
-/

section

open Filter Asymptotics
open scoped Pointwise

namespace Erdos1109

/--
`f N` is the largest size of a subset `A ⊆ {1, ..., N}` such that every element
of `A + A` is squarefree.
-/
noncomputable def f (N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N ∧ (∀ n ∈ A + A, Squarefree n) ∧ A.card = k}

end Erdos1109
