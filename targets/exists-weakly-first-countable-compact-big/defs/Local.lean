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
import Defs.CombinatoricsSimpleGraphClique
import Defs.CombinatoricsSimpleGraphColoringVertex
import Defs.FieldTheoryMilnorKTheory
import Defs.GroupTheoryRationalClasses
import Defs.NumberTheoryPrimitive

/-! Ported mechanically from `FormalConjectures/Paper/WeaklyFirstCountable.lean` at registry commit d8d031d4998c78575159ccab9a7a9e95ce043883 (google-deepmind/formal-conjectures, Apache-2.0) by gate/tools/wave.py (F14-T19): the file's own definitions, without the conjectures it states and their tests. The module syntax is stripped so the gate elaborates it under `import Mathlib`; nothing else is changed. -/

/-!
# Conjectures about Weakly First Countable spaces

This file formalizes the notion of a weakly first countable topological space and some conjectures
around those.

*References:*
* [Ar2013] Arhangeliski, Alexandr. "Selected old open problems in general topology."
  Buletinul Academiei de Ştiinţe a Republicii Moldova. Matematica 73.2-3 (2013): 37-46.
  https://www.math.md/files/basm/y2013-n2-3/y2013-n2-3-(pp37-46).pdf.pdf
* [Ya1976] Yakovlev, N. N. "On the theory of o-metrizable spaces."
  Doklady Akademii Nauk. Vol. 229. No. 6. Russian Academy of Sciences, 1976.
  https://www.mathnet.ru/links/016f74007f9f96fa3aadae05cbd98457/dan40570.pdf (in Russian)
-/

section

open TopologicalSpace Topology Filter
open scoped Cardinal

namespace WeaklyFirstCountable

universe u

/-- A topological space $X$ is called *weakly first countable* if there exists a function
$N : X → ℕ → Set X$, such that:

* For all $x : X, n : ℕ$ we have $x ∈ V x n$
* For all $x : X, n : ℕ$: $V x (n + 1) ⊆ V x n$
* $O ⊆ X$ is open iff $∀ x ∈ O, ∃ n : ℕ, V x n ⊆ O$
-/
class WeaklyFirstCountableTopology (X : Type*) [TopologicalSpace X] : Prop where
  nhds_countable_weak_basis :
    ∃ V : X → ℕ → Set X,
      (∀ (x : X), Antitone (V x) ∧ ∀ (n : ℕ), x ∈ V x n) ∧
        ∀ O : Set X, IsOpen O ↔ ∀ x ∈ O, ∃ k : ℕ, V x k ⊆ O

/-- A cellular family is a pairwise-disjoint collection of nonempty open sets. -/
def IsCellularFamily (X : Type u) [TopologicalSpace X] (F : Set (Set X)) : Prop :=
  F.PairwiseDisjoint id ∧ ∀ U ∈ F, IsOpen U ∧ U.Nonempty

/-- The Souslin number of a topological space is the supremum of the cardinalities of its
cellular families. -/
noncomputable def souslinNumber (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  ⨆ F : {F : Set (Set X) // IsCellularFamily X F}, #(F : Set (Set X))

/-- A space has countable Souslin number when its Souslin number is at most `ℵ₀`. -/
class HasCountableSouslinNumber (X : Type u) [TopologicalSpace X] : Prop where
  souslinNumber_le : souslinNumber X ≤ ℵ₀

/-- Every first countable space is weakly first countable,
simply take $N x$ as a countable neighborhood basis of $x$. -/

instance FirstCountableTopology.weaklyFirstCountableTopology (X : Type*) [TopologicalSpace X]
    [FirstCountableTopology X] : WeaklyFirstCountableTopology X := by
  have has_basis: ∀ a : X, ∃ x : ℕ → Set X, (𝓝 a).HasAntitoneBasis x := by
    intro a
    rw [← Filter.isCountablyGenerated_iff_exists_antitone_basis]
    exact FirstCountableTopology.nhds_generated_countable a
  let U : X → ℕ → Set X := fun x ↦ (has_basis x).choose
  have hU : ∀ x, (𝓝 x).HasAntitoneBasis (U x) :=
    fun x ↦ Exists.choose_spec (has_basis x)
  use U
  constructor
  · exact fun x ↦ ⟨(hU x).antitone, fun n ↦ mem_of_mem_nhds (HasAntitoneBasis.mem (hU x) n)⟩
  intro O
  rw [isOpen_iff_mem_nhds]
  constructor <;> intro h x hx
  · exact (HasAntitoneBasis.mem_iff (hU x)).mp (h x hx)
  · obtain ⟨n, hn⟩ := h x hx
    exact mem_of_superset (HasAntitoneBasis.mem (hU x) n) hn

/-- Every separable space has countable Souslin number. -/

instance hasCountableSouslinNumber_of_separable (X : Type u) [TopologicalSpace X]
    [SeparableSpace X] : HasCountableSouslinNumber X where
  souslinNumber_le := by
    refine ciSup_le' fun F ↦ ?_
    exact (F.property.1.countable_of_isOpen
      (fun U hU ↦ (F.property.2 U hU).1)
      (fun U hU ↦ (F.property.2 U hU).2)).le_aleph0

end WeaklyFirstCountable
