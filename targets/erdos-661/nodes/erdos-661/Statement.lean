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
import Defs.DataSetTriplewise
import Defs.DataSymSym2
import Defs.Geometry2d
import Defs.GeometryMetric
import Defs.Local
import Defs.LogicEquivFinRotate

/-! Erdős problem 661: Are there, for all large $n$, some points $x_1,\ldots,x_n,y_1,\ldots,y_n\in \mathbb{R}^2$ such that the number of distinct distances $d(x_i,y_j)$ is $$o\left(\frac{n}{\sqrt{\log n}} — imported from google-deepmind/formal-conjectures (FormalConjectures/ErdosProblems/661.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open Filter Finset EuclideanGeometry
open Erdos661

theorem Opn.erdos_661 :
    (fun n => (minimalCrossDistances ℝ² n : ℝ)) =o[atTop]
      (fun (n : ℕ) => (n : ℝ) / (n : ℝ).log.sqrt) := by
  sorry
