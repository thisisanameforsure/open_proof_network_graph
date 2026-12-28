import Mathlib
import Defs.Local
import Defs.NumberTheoryLacunary
import Nodes.«variant-d657f073».Context
open MeasureTheory AddCircle Filter Topology Asymptotics Finset Real
open Erdos996

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex. -/
/-- For each positive exponent there is a mean-zero circle function with the prescribed
Fourier tail and a doubling sequence. Excursions recur on a set of positive Haar measure,
and their probabilities exceed each summable nonnegative envelope infinitely often. -/
theorem Opn.erdos_996_excursion_probabilities_exceed_every_summable_envelope :
    ∀ C : ℝ, 0 < C → ∃ (f : Lp ℂ 2 (haarAddCircle (T := 1))) (n : ℕ → ℕ) (δ : ℝ),
      0 < δ ∧ (1 ≤ n 0 ∧ ∀ k, 2 * n k ≤ n (k+1)) ∧
      ((fun k => (eLpNorm (⇑f - Erdos996.fourierPartial f k) 2 (haarAddCircle (T := 1))).toReal) =O[atTop]
        (fun k => 1 / (log (log (log k))) ^ C)) ∧
      (∫ t, f t ∂(haarAddCircle (T := 1))) = 0 ∧
      0 < (haarAddCircle (T := 1)) {x | ∃ᶠ N in atTop, δ ≤ ‖(∑ k ∈ Finset.range N, f (n k • x)) / (N : ℂ)‖} ∧
      ∀ b : ℕ → ENNReal, (∑' N, b N) ≠ ⊤ → ∃ᶠ N in atTop,
        b N < (haarAddCircle (T := 1)) {x | δ ≤ ‖(∑ k ∈ Finset.range N, f (n k • x)) / (N : ℂ)‖} := by
  sorry
