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

/-! Ported mechanically from `FormalConjectures/OEIS/218585.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Partitions $n = x + y$ with $x^2 + xy + y^2$ prime

For $n \ge 1$, $a(n)$ is the number of ways to write $n$ as $x + y$ with $0 < x \le y$ such that
$x^2 + xy + y^2$ is prime.

*References:*
- [A218585](https://oeis.org/A218585)
- E. Hecke, "Eine neue Art von Zetafunktionen und ihre Beziehungen zur Verteilung der Primzahlen.
  Zweite Mitteilung", Math. Z. **6** (1920), 11–51.
-/

section

namespace OeisA218585

/-- Number of ways to write $n = x + y$ with $0 < x \le y$ and $x^2 + xy + y^2$ prime. -/
def a (n : ℕ) : ℕ :=
  ∑ x ∈ Finset.Icc 1 (n / 2),
    let y := n - x
    if Nat.Prime (x ^ 2 + x * y + y ^ 2) then 1 else 0

/-- For a prime $p \equiv 1 \pmod 3$, `xp p` is the unique integer $x > 0$ such that
$p = x^2 + xy + y^2$ with $x > y > 0$ (or $0$ if no such representation exists). -/
def xp (p : ℕ) : ℕ :=
  ((List.range p).find? fun x =>
    (List.range x).any fun y => 0 < y && x ^ 2 + x * y + y ^ 2 == p).getD 0

/-- For a prime $p \equiv 1 \pmod 3$, `yp p` is the unique integer $y > 0$ such that
$p = x^2 + xy + y^2$ with $x > y > 0$ (or $0$ if no such representation exists). -/
def yp (p : ℕ) : ℕ :=
  ((List.range p).find? fun y =>
    0 < y && (List.Ico (y + 1) p).any fun x => x ^ 2 + x * y + y ^ 2 == p).getD 0

end OeisA218585
