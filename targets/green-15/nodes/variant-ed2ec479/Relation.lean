-- relation: resolves
import Mathlib
import Defs.CombinatoricsAPBasic

open Set
open scoped NNReal

theorem relation :
    (∃ f : ℕ → ℤ, LipschitzWith 8 f ∧
      IsAPOfLengthFree {((n, f n) : ℤ × ℤ) | (n : ℕ)} 3) →
    (∃ K : ℝ≥0, ∃ f : ℕ → ℤ, LipschitzWith K f ∧
      IsAPOfLengthFree {((n, f n) : ℤ × ℤ) | (n : ℕ)} 3) := by
  rintro ⟨f, hLip, hFree⟩
  exact ⟨8, f, hLip, hFree⟩
