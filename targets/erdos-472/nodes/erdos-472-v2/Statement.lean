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
import Defs.FieldTheoryMilnorKTheory
import Defs.GroupTheoryRationalClasses
import Defs.Local

/-! Erdős problem 472: Given a finite sequence of primes $q_1<\cdots<q_m$, extend it by taking $q_{n+1}$ to be the smallest prime of the form $q_n+q_i-1$ for $n\geq m$. Here $1 \le i < n$, as Erdős and Graham state it (1980, p. 94). — revised from the statement imported from google-deepmind/formal-conjectures (FormalConjectures/ErdosProblems/472.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0), which let the current term be its own partner; the registry made the same correction (056f89f594851aeec2851ae99654f0fc7237f683) -/

open Erdos472

theorem Opn.erdos_472 :
    ∃ m : ℕ, ∃ q : ℕ → ℕ, InitialPrimeSegment m q ∧
      ∀ t : ℕ, m ≤ t →
        IsLeast {r : ℕ | Nat.Prime r ∧ q (t - 1) < r ∧
          ∃ i : ℕ, i < t - 1 ∧ r = q (t - 1) + q i - 1} (q t) := by
  sorry
