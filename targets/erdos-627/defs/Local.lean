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

/-! Ported mechanically from `FormalConjectures/ErdosProblems/627.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Erdős Problem 627

*References:*
- [erdosproblems.com/627](https://www.erdosproblems.com/627)
- [AFM25] Araujo, I. and Filipe, R. and Miyazaki, R., *A note on the maximum ratio between
  chromatic number and clique number*. arXiv:2512.16062 (2025).
- [Er61d] Erdős, P., *Graph theory and probability. II*. Canadian J. Math. (1961), 346-352.
- [Er67c] Erdős, P., *Some remarks on chromatic graphs*. Colloq. Math. (1967), 253-256.
- [Er69b] Erdős, P., *Problems and results in chromatic graph theory*. Proof Techniques in Graph
  Theory (Proc. Second Ann Arbor Graph Theory Conf., Ann Arbor, Mich., 1968) (1969), 27-35.
- [My55] Mycielski, J., *Sur le coloriage des graphs*. Colloquium Mathematicum 3 (1955), 161–162.
  [doi:10.4064/cm-3-2-161-162](https://doi.org/10.4064/cm-3-2-161-162)
- [Zy52] Zykov, A. A., *On some properties of linear complexes*. Amer. Math. Soc. Translation
  (1952), 33.
-/

section

open Filter SimpleGraph
open scoped Topology Asymptotics

namespace Erdos627

/--
`maxChromaticCliqueRatio n` is $f(n)$, the maximum of $\chi(G)/\omega(G)$ over all graphs $G$ on
$n$ vertices.

A graph on `Fin n` is finite, so its chromatic number (an element of `ℕ∞`) is finite and
`ENat.toNat` returns it. The maximum is taken over the finitely many graphs on `Fin n`, so the
supremum is attained. For $n = 0$ the only graph is empty, with $\chi = \omega = 0$, and the
convention $0 / 0 = 0$ gives $f(0) = 0$; this does not affect any asymptotic statement below.
-/
noncomputable def maxChromaticCliqueRatio (n : ℕ) : ℝ :=
  ⨆ G : SimpleGraph (Fin n), (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ)

end Erdos627
