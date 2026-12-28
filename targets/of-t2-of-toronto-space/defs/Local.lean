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
import Defs.CombinatoricsAdditiveVCDim
import Defs.CombinatoricsSetFamilyVCDim
import Defs.DataSetDensity
import Defs.DataSetInterval
import Defs.OrderIntervalFinsetBasic
import Defs.OrderIntervalFinsetNat

/-! Ported mechanically from `FormalConjectures/Wikipedia/Toronto.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Toronto spaces

A *Toronto space* is a topological space
which is homeomorphic to all of its subspaces of same cardinality.

It is conjectured that every T2, Toronto space is discrete.
W.R. Brian proved that this holds under GCH.

*References:*
 - [Wikipedia](https://en.wikipedia.org/wiki/Toronto_space)
 - [The Toronto problem](https://wrbrian.wordpress.com/wp-content/uploads/2012/01/thetorontoproblem.pdf) by *W.R. Brian*
-/

section

namespace Toronto

open Cardinal

variable (X : Type*) [TopologicalSpace X]

/-- A *Toronto space* is a topological space
which is homeomorphic to all of its subspaces of same cardinality.
-/
class TorontoSpace where
  toronto : ∀ ⦃Y : Set X⦄, #Y = #X → Y ≃ₜ X

/-- Every finite space is Toronto, since
the only subspace with same cardinality is the space itself.
-/

instance Finite.torontoSpace [Finite X] : TorontoSpace X where
  toronto := by
    intro Y hY
    have eq : Y = Set.univ := by
      refine (Set.eq_univ_iff_ncard Y).mpr ?_
      have : Y.ncard = (#↑Y).toNat := by
        exact rfl
      rw [this, hY]
      exact rfl
    rw [eq]
    exact Homeomorph.Set.univ X

-- TODO: Add implication that this holds under the GCH

end Toronto
