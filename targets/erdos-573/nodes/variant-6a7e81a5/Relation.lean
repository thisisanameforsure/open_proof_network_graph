-- relation: refutes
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

/-! Erdős problem 573: Is it true that $$\mathrm{ex}(n;\{C_3,C_4\})\sim (n/2)^{3/2}?$$ A problem of Erdős and Simonovits. — imported from google-deepmind/formal-conjectures (FormalConjectures/ErdosProblems/573.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open Filter Asymptotics SimpleGraph
open scoped Classical
open Erdos573

theorem relation :
    (∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧
      (1 + (1 / 100000 : ℝ)) * ((n : ℝ) / 2) ^ (3 / 2 : ℝ) <
        (cycleExtremalNumber {3, 4} n : ℝ)) →
    ¬ ((fun n : ℕ ↦ (cycleExtremalNumber {3, 4} n : ℝ)) ~[atTop]
      fun n : ℕ ↦ ((n : ℝ) / 2) ^ (3 / 2 : ℝ)) := by
  intro hgap h
  have hnonzero : ∀ᶠ m : ℕ in atTop, ((m : ℝ) / 2) ^ (3 / 2 : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    exact ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)
  have hratio := (isEquivalent_iff_tendsto_one hnonzero).mp h
  have hub := hratio.eventually_lt_const (show (1 : ℝ) < 1 + 1 / 100000 by norm_num)
  obtain ⟨B, hB⟩ := eventually_atTop.1 hub
  obtain ⟨n, hn, hnGap⟩ := hgap (max 1 B)
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hdiv : 0 < ((n : ℝ) / 2) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hnratio := hB n ((le_max_right _ _).trans hn)
  have hnupper := (div_lt_iff₀ hdiv).mp hnratio
  exact (not_lt_of_ge hnupper.le) hnGap
