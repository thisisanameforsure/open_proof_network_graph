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
import Defs.DataSetTriplewise
import Defs.DataSymSym2
import Defs.FieldTheoryMilnorKTheory
import Defs.Geometry2d
import Defs.GeometryMetric
import Defs.GroupTheoryRationalClasses
import Defs.Local
import Defs.LogicEquivFinRotate

/-! Erdős problem 96: If $n$ points in $\mathbb{R}^2$ form a convex polygon then there are $O(n)$ many pairs which are distance $1$ apart. — imported from google-deepmind/formal-conjectures (FormalConjectures/ErdosProblems/96.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open Filter
open EuclideanGeometry
open scoped EuclideanGeometry
open Finset
open Erdos96

/-- A family of convex point sets of unbounded unit-distance density refutes a linear bound. -/
theorem relation :
    (∀ k : ℕ, ∃ A : Finset (EuclideanSpace ℝ (Fin 2)),
      k < A.card ∧ EuclideanGeometry.ConvexIndep (A : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (k + 1) * A.card ≤ 2 * unitDistNum A) →
    ¬ ((fun n => (Erdos96.maxConvexUnitDistances n : ℝ)) =O[Filter.atTop] fun n => (n : ℝ)) := by
  intro hdensity hlinear
  rw [Asymptotics.isBigO_iff] at hlinear
  obtain ⟨C, hC⟩ := hlinear
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * C)
  let k := N + m
  have hNk : N ≤ k := Nat.le_add_right _ _
  have hmk : m ≤ k + 1 := by dsimp [k]; omega
  have hCk : 2 * C < (↑(k + 1) : ℝ) := hm.trans_le (by exact_mod_cast hmk)
  obtain ⟨A, hcard, hconvex, hd⟩ := hdensity k
  have hbounded : BddAbove (Erdos96.convexUnitDistanceCounts A.card) := by
    use A.card.choose 2
    rintro _ ⟨points, hpoints, _, rfl⟩
    rw [← hpoints]
    exact unitDistNum_le_choose_two points
  have hle : unitDistNum A ≤ Erdos96.maxConvexUnitDistances A.card :=
    le_csSup hbounded ⟨A, rfl, hconvex, rfl⟩
  have hb := hN A.card (hNk.trans hcard.le)
  rw [Real.norm_natCast, Real.norm_natCast] at hb
  have e1 : (↑(k + 1) : ℝ) * (A.card : ℝ) ≤ 2 * (unitDistNum A : ℝ) := by exact_mod_cast hd
  have e2 : (unitDistNum A : ℝ) ≤ (Erdos96.maxConvexUnitDistances A.card : ℝ) := by
    exact_mod_cast hle
  have hpos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hcard)
  nlinarith [mul_pos (sub_pos.mpr hCk) hpos]
