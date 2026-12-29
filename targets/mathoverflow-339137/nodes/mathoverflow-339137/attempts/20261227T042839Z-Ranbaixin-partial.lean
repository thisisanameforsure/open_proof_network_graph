/-
Copyright 2025 The Formal Conjectures Authors.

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
import Defs.Local
import Defs.ProblemGreensOpenProblems28

/-! Mathoverflow 339137 — imported from google-deepmind/formal-conjectures (FormalConjectures/Mathoverflow/339137.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open scoped Polynomial
open Mathoverflow339137

theorem Opn.mathoverflow_339137 (P Q R : ℝ[X]) (hP: P.Monic) (hQ : Q.Monic) (hp : ∀ c ∈ P.coeffs, 0 ≤ c) (hq : ∀ c ∈ Q.coeffs, 0 ≤ c) (h : R = P * Q) (hR : IsZeroOne R) :
    IsZeroOne P ∧ IsZeroOne Q := by
  -- approach: A counterexample has an irrational complementary pair and at least seven exceptional positions. If one factor has a single exception the other needs seven. A lower bound on nonzero coefficients remains open.
  -- licence: CDLA-Permissive-2.0
  have pieces : ((IsZeroOne P ∧ IsZeroOne Q) ∨
          ∃ d i j : ℕ, 0 < d ∧ i + d = P.natDegree ∧ j + d = Q.natDegree ∧
            0 < P.coeff i ∧ 0 < Q.coeff j ∧ P.coeff i + Q.coeff j = 1 ∧
            IsIntegral ℤ (P.coeff i) ∧ IsIntegral ℤ (Q.coeff j) ∧
            Irrational (P.coeff i) ∧ Irrational (Q.coeff j) ∧
            (P.coeff i < 1 / 2 ∨ Q.coeff j < 1 / 2) ∧
            7 ≤ (P.support.filter fun t => P.coeff t ≠ 1).card +
              (Q.support.filter fun t => Q.coeff t ≠ 1).card ∧
            ((P.support.filter fun t => P.coeff t ≠ 1).card = 1 → 7 ≤ (Q.support.filter fun t => Q.coeff t ≠ 1).card) ∧
            ((Q.support.filter fun t => Q.coeff t ≠ 1).card = 1 → 7 ≤ (P.support.filter fun t => P.coeff t ≠ 1).card)) ∧
      (((P.support.filter fun t => P.coeff t ≠ 1).card +
              (Q.support.filter fun t => Q.coeff t ≠ 1).card ≤ 6 ∨
            ((P.support.filter fun t => P.coeff t ≠ 1).card = 1 ∧ (Q.support.filter fun t => Q.coeff t ≠ 1).card ≤ 6) ∨
            ((Q.support.filter fun t => Q.coeff t ≠ 1).card = 1 ∧ (P.support.filter fun t => P.coeff t ≠ 1).card ≤ 6)) ∨
        (↑(P.coeffs ∪ Q.coeffs) : Set ℝ) ⊆ Set.Ici (1 / 2)) := by
    refine ⟨?_, ?_⟩
    ·
      -- label: Irrational pair and exclusion of six against one
      -- claim: $P,Q\text{ binary or }p_i+q_j=1,\ 0<\min(p_i,q_j)<1/2,\ m+n\ge7,\ (\min(m,n)=1\Rightarrow\max(m,n)\ge7)$
      -- Write m and n for the exceptional counts of P and Q.
      -- The two irrational coefficients occur at the same positive
      -- distance below the leading terms of the monic factors. Here E
      -- counts coefficient positions outside zero and one in each factor.
      have collision : (IsZeroOne P ∧ IsZeroOne Q) ∨
          ∃ d i j : ℕ, 0 < d ∧ i + d = P.natDegree ∧ j + d = Q.natDegree ∧
            0 < P.coeff i ∧ 0 < Q.coeff j ∧ P.coeff i + Q.coeff j = 1 ∧
            IsIntegral ℤ (P.coeff i) ∧ IsIntegral ℤ (Q.coeff j) ∧
            Irrational (P.coeff i) ∧ Irrational (Q.coeff j) ∧
            (P.coeff i < 1 / 2 ∨ Q.coeff j < 1 / 2) ∧
            7 ≤ (P.support.filter fun t => P.coeff t ≠ 1).card +
              (Q.support.filter fun t => Q.coeff t ≠ 1).card ∧
            ((P.support.filter fun t => P.coeff t ≠ 1).card = 1 → 7 ≤ (Q.support.filter fun t => Q.coeff t ≠ 1).card) ∧
            ((Q.support.filter fun t => Q.coeff t ≠ 1).card = 1 → 7 ≤ (P.support.filter fun t => P.coeff t ≠ 1).card) := by sorry
      exact collision
    ·
      -- label: A lower bound in the remaining case
      -- claim: $m+n\le6\ \lor\ (\min(m,n)=1\land\max(m,n)\le6)\ \lor\ \min(\mathrm{coeffs}(P)\cup\mathrm{coeffs}(Q))\ge 1/2$
      -- Outside the cases excluded by the first lemma, bound
      -- every supported coefficient of either factor from below.
      have threshold :
          ((P.support.filter fun t => P.coeff t ≠ 1).card +
              (Q.support.filter fun t => Q.coeff t ≠ 1).card ≤ 6 ∨
            ((P.support.filter fun t => P.coeff t ≠ 1).card = 1 ∧ (Q.support.filter fun t => Q.coeff t ≠ 1).card ≤ 6) ∨
            ((Q.support.filter fun t => Q.coeff t ≠ 1).card = 1 ∧ (P.support.filter fun t => P.coeff t ≠ 1).card ≤ 6)) ∨
            (↑(P.coeffs ∪ Q.coeffs) : Set ℝ) ⊆ Set.Ici (1 / 2) := by sorry
      exact threshold
  rcases pieces with ⟨done | ⟨d,i,j,_,_,_,pi,qj,_,_,_,_,_,hs,seven,whenP,whenQ⟩,bound⟩
  · exact done
  rcases bound with few | bound
  · omega
  rcases hs with hi | hj
  · have mem := Polynomial.mem_coeffs_iff.mpr ⟨i, Polynomial.mem_support_iff.mpr pi.ne', rfl⟩
    exact False.elim (hi.not_ge (bound (Finset.mem_union.mpr (Or.inl mem))))
  · have mem := Polynomial.mem_coeffs_iff.mpr ⟨j, Polynomial.mem_support_iff.mpr qj.ne', rfl⟩
    exact False.elim (hj.not_ge (bound (Finset.mem_union.mpr (Or.inr mem))))
