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

/-! Ported mechanically from `FormalConjectures/OEIS/228624.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Determinant of square/cube sum matrix

Determinant of the $n \times n$ matrix with $(i,j)$-entry ($i, j = 1, \dots, n$) equal to $1$ or
$0$ according as $i + j$ is a square or not.

*References:*
- [A228624](https://oeis.org/A228624)
-/

section

namespace OeisA228624

open Matrix

/-- Determinant of the $n \times n$ matrix with $(i,j)$-entry ($i, j = 1, \dots, n$) equal to $1$
or $0$ according as $i + j$ is a square or not. -/
def a (n : ℕ) : ℤ :=
  let M : Matrix (Fin n) (Fin n) ℤ := fun i j =>
    let sum_one_based : ℕ := i.val + j.val + 2
    if (Nat.sqrt sum_one_based) ^ 2 = sum_one_based then 1 else 0
  M.det

/-- Determinant of the $n \times n$ matrix with $(i,j)$-entry ($i, j = 1, \dots, n$) equal to $1$
or $0$ according as $i + j$ is a perfect cube or not. -/
def b (n : ℕ) : ℤ :=
  let M : Matrix (Fin n) (Fin n) ℤ := fun i j =>
    let sum_one_based : ℕ := i.val + j.val + 2
    if ∃ m ≤ sum_one_based, m ^ 3 = sum_one_based then 1 else 0
  M.det

end OeisA228624
