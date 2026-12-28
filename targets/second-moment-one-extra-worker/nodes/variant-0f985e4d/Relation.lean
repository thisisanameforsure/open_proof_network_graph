-- relation: refutes
import Mathlib
import Defs.CombinatoricsStableMarriageUnbalanced
open Filter
open StableMarriage.Unbalanced
open scoped Topology

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex. -/
theorem relation :
    (∀ C : ℝ, 0 ≤ C → ∀ᶠ P : ℕ in atTop,
      let n := 16 * P ^ 4
      let μ := expectedNumStableMatchings n (n + 1)
      let m := secondMomentNumStableMatchings n (n + 1)
      C * μ ^ 2 < m ∧ Real.exp (-75) * (n : ℝ) ^ 2 / (230400 * Real.log n) ≤ m - μ ^ 2) → ¬ (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      secondMomentNumStableMatchings n (n + 1) ≤
        C * (expectedNumStableMatchings n (n + 1)) ^ 2) := by
  intro gaps h
  obtain ⟨C, hC, hev⟩ := h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.mp (gaps C hC.le)
  let P := max N P₀
  have hPN : N ≤ P := le_max_left _ _
  have hP : P ≤ 16 * P ^ 4 := by
    have hpow := Nat.le_self_pow (by decide : 4 ≠ 0) P
    omega
  exact (not_lt_of_ge (hN _ (hPN.trans hP))) (hP₀ P (le_max_right _ _)).1
