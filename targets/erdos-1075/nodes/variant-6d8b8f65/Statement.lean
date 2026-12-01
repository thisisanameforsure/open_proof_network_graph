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
import Defs.AnalysisSpecialFunctionsAdditiveCharacter
import Defs.CombinatoricsHypergraphBasic
import Defs.CombinatoricsHypergraphFinite
import Defs.CombinatoricsSetFamilyPropertyB
import Nodes.«variant-6d8b8f65».Context

open Filter Asymptotics

open Finset
open Fin.NatCast
open scoped BigOperators

/-- Gu's blow-ups have the given total edge count and control the number of edges in
  every induced subgraph. Here `k` is the cycle parameter and `M` is the blow-up scale. -/
theorem Opn.erdos_1075_five_uniform_blowups :
    ∀ k M : ℕ, 0 < k →
      ∃ H : Finset (Finset (Fin (30 * k * M))), H.IsUniform 5 ∧
        (H.card : ℝ) = ((6 * (k : ℝ)) ^ 5 + 72 * (k : ℝ) ^ 2) * (M : ℝ) ^ 5 ∧
        ∀ S : Finset (Fin (30 * k * M)),
          ((H.hypergraphInduce S).card : ℝ) ≤
            (1 / 3125 + 1 / (24 * (k : ℝ))) * (S.card : ℝ) ^ 5 := by
  sorry
