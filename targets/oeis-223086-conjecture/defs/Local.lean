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

/-! Ported mechanically from `FormalConjectures/OEIS/223086.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Trajectory of $64$ under the map $n \to \text{A006368}(n)$

The map is given by
$$f(n) = \begin{cases}
3n/2 & \text{if } n \equiv 0 \pmod 2, \\
(3n+1)/4 & \text{if } n \equiv 1 \pmod 4, \\
(3n-1)/4 & \text{if } n \equiv 3 \pmod 4.
\end{cases}$$

*References:*
- [A223086](https://oeis.org/A223086)
-/

section

namespace OeisA223086

/-- The map $f(n) = 3n/2$ if $n$ is even, $(3n+1)/4$ if $n \equiv 1 \pmod 4$, and
$(3n-1)/4$ if $n \equiv 3 \pmod 4$. -/
def step (k : ℕ) : ℕ :=
  if k % 2 = 0 then
    (3 * k) / 2
  else if k % 4 = 1 then
    (3 * k + 1) / 4
  else
    (3 * k - 1) / 4

/-- Trajectory of $64$ under the map `step`, indexed from $n = 1$. -/
def a (n : ℕ) : ℕ :=
  Nat.iterate step (n - 1) 64

end OeisA223086
