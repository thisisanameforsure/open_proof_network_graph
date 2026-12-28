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

/-! Ported mechanically from `FormalConjectures/OEIS/67836.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Euclid–Fortunate prime coverage

OEIS A067836 starts with $2$. Each later term is the gap from the product of all previous terms to
the least prime strictly greater than that product plus one.

*References:*
- [OEIS A067836](https://oeis.org/A067836)
-/

section

namespace OeisA67836

/-- The finite set in which the least prime strictly above `n` is sought. -/
def primeCandidates (n : ℕ) : Finset ℕ :=
  (Finset.Icc (n + 1) (2 * (n + 1))).filter Nat.Prime

/-- Bertrand's postulate makes the finite prime-candidate set nonempty. -/

lemma primeCandidates_nonempty (n : ℕ) : (primeCandidates n).Nonempty := by
  obtain ⟨p, hp, hnp, hp_le⟩ := Nat.bertrand (n + 1) (by omega)
  refine ⟨p, ?_⟩
  simp only [primeCandidates, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨by omega, hp_le⟩, hp⟩

/-- The least prime strictly greater than `n`, found in the Bertrand interval. -/
def leastPrimeAbove (n : ℕ) : ℕ :=
  (primeCandidates n).min' (primeCandidates_nonempty n)

/-- The recursive state records the latest term and the product of all official terms so far. -/
structure State where
  term : ℕ
  product : ℕ

/-- The state after `n` official terms, with the empty state initialized by term and product one. -/
def state : ℕ → State
  | 0 => ⟨1, 1⟩
  | n + 1 =>
      let previous := state n
      let next := leastPrimeAbove (previous.product + 1) - previous.product
      ⟨next, previous.product * next⟩

/-- OEIS A067836, with the convenience value `a 0 = 1` preceding its official first term. -/
def a (n : ℕ) : ℕ :=
  (state n).term

end OeisA67836
