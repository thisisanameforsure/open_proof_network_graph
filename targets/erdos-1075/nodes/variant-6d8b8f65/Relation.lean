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
import Defs.AnalysisSpecialFunctionsAdditiveCharacter
import Defs.CombinatoricsHypergraphBasic
import Defs.CombinatoricsHypergraphFinite
import Defs.CombinatoricsSetFamilyPropertyB

open Filter Asymptotics

/-- The positive family of 5-uniform blow-ups refutes the common density improvement. -/
theorem relation :
    (∀ k M : ℕ, 0 < k →
      ∃ H : Finset (Finset (Fin (30 * k * M))), H.IsUniform 5 ∧
        (H.card : ℝ) = ((6 * (k : ℝ)) ^ 5 + 72 * (k : ℝ) ^ 2) * (M : ℝ) ^ 5 ∧
        ∀ S : Finset (Fin (30 * k * M)),
          ((H.hypergraphInduce S).card : ℝ) ≤
            (1 / 3125 + 1 / (24 * (k : ℝ))) * (S.card : ℝ) ^ 5) →
    ¬ (∀ r : ℕ, 3 ≤ r → ∃ c : ℝ, (r : ℝ)⁻¹ ^ r < c ∧
    ∀ ε : ℝ, 0 < ε → ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
        H.IsUniform r → (1 + ε) * ((n : ℝ) / r) ^ r ≤ H.card →
          ∃ S : Finset (Fin n), S.card = m n ∧
            c * (S.card : ℝ) ^ r ≤ (H.hypergraphInduce S).card) := by
  classical
  intro construction claim
  obtain ⟨c,hc,hdense⟩ := claim 5 (by decide)
  norm_num at hc
  let δ := c-1/3125
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let n := max 2 (⌊1/(24*δ)⌋₊+1)
  have hn2 : 2 ≤ n := le_max_left .. 
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn' : 1/(24*δ) < (n : ℝ) := by
    apply (Nat.lt_floor_add_one _).trans_le
    exact_mod_cast le_max_right 2 (⌊1/(24*δ)⌋₊+1)
  have gap : 1/3125 + 1/(24*(n:ℝ)) < c := by
    have h := (div_lt_iff₀ (show 0 < 24*δ by positivity)).mp hn'
    have g : 1/(24*(n:ℝ)) < δ := (div_lt_iff₀ (by positivity)).mpr (by linarith only [h])
    dsimp [δ] at g
    linarith
  let ε := 1/(4*(3*(n:ℝ))^3)
  obtain ⟨m,hm,hev⟩ := hdense ε (by dsimp [ε]; positivity)
  have hm' : ∀ᶠ N in atTop, 1 ≤ m N := hm.eventually (eventually_ge_atTop 1)
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hev.and hm')
  let M := T+1
  let N := 30*n*M
  have hN : T ≤ N := (Nat.le_succ T).trans (Nat.le_mul_of_pos_left M (by positivity))
  obtain ⟨allH,hmN⟩ := hT N hN
  obtain ⟨H, huniform, hcount, upper⟩ := construction n M (by omega)
  have enough : (1+ε)*((N:ℝ)/5)^5 ≤ H.card := by
    rw [hcount]
    apply le_of_eq
    dsimp only [N,ε]
    push_cast
    field_simp [hn.ne']
    ring
  obtain ⟨S, hS, lower⟩ := allH H huniform enough
  have positive : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  exact (not_lt_of_ge (lower.trans (upper S))) (mul_lt_mul_of_pos_right gap (pow_pos positive 5))
