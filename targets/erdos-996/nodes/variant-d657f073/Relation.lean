-- relation: refutes
import Mathlib
import Defs.Local
import Defs.NumberTheoryLacunary
open MeasureTheory AddCircle Filter Topology Asymptotics Finset Real
open Erdos996

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex. -/
theorem relation :
    (∀ C : ℝ, 0 < C → ∃ (f : Lp ℂ 2 (haarAddCircle (T := 1))) (n : ℕ → ℕ) (δ : ℝ),
      0 < δ ∧ (1 ≤ n 0 ∧ ∀ k, 2 * n k ≤ n (k+1)) ∧
      ((fun k => (eLpNorm (⇑f - Erdos996.fourierPartial f k) 2 (haarAddCircle (T := 1))).toReal) =O[atTop]
        (fun k => 1 / (log (log (log k))) ^ C)) ∧
      (∫ t, f t ∂(haarAddCircle (T := 1))) = 0 ∧
      0 < (haarAddCircle (T := 1)) {x | ∃ᶠ N in atTop, δ ≤ ‖(∑ k ∈ Finset.range N, f (n k • x)) / (N : ℂ)‖} ∧
      ∀ b : ℕ → ENNReal, (∑' N, b N) ≠ ⊤ → ∃ᶠ N in atTop,
        b N < (haarAddCircle (T := 1)) {x | δ ≤ ‖(∑ k ∈ Finset.range N, f (n k • x)) / (N : ℂ)‖}) → ¬ (∃ (C : ℝ), 0 < C ∧ ∀ (f : Lp ℂ 2 (haarAddCircle (T := 1))) (n : ℕ → ℕ),
    IsLacunary n →
    (fun k => (eLpNorm (⇑f - fourierPartial f k) 2 (haarAddCircle (T := 1))).toReal) =O[atTop]
    (fun k => 1 / (log (log (log k))) ^ C)
    →
    ∀ᵐ x, Tendsto (fun N => (∑ k ∈ .range N, f (n k • x)) / N) atTop
    (𝓝 (∫ t, f t ∂haarAddCircle))) := by
  intro examples root
  obtain ⟨C, hC, universal⟩ := root
  obtain ⟨f, n, δ, hδ, hn, ht, hi, hpos, _⟩ := examples C hC
  have hposn (k : ℕ) : 0 < n k := by
    induction k with
    | zero => exact hn.1
    | succ k ih => have h := hn.2 k; omega
  have lac : IsLacunary n := by
    refine ⟨3 / 2, by norm_num, Filter.Eventually.of_forall fun k => ?_⟩
    have hb : (2 : ℝ) * n k ≤ n (k+1) := by exact_mod_cast hn.2 k
    have hp : (0 : ℝ) < n k := by exact_mod_cast hposn k
    linarith
  have conv := universal f n lac ht
  have hv : (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) =
      MeasureTheory.Measure.map id (AddCircle.haarAddCircle (T := 1)) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
  rw [hv, MeasureTheory.Measure.map_id] at conv
  have hzero := MeasureTheory.ae_iff.1 conv
  refine (ne_of_gt hpos) (MeasureTheory.measure_mono_null (fun x hx => ?_) hzero)
  simp only [Set.mem_setOf_eq] at hx ⊢
  intro hlim
  rw [hi] at hlim
  have ev : ∀ᶠ N in atTop, ‖(∑ k ∈ Finset.range N, f (n k • x)) / (N : ℂ)‖ < δ := by
    have h := hlim.norm
    simp only [norm_zero] at h
    exact h.eventually (gt_mem_nhds hδ)
  obtain ⟨N, hN, hlt⟩ := (hx.and_eventually ev).exists
  exact lt_irrefl _ (hN.trans_lt hlt)
