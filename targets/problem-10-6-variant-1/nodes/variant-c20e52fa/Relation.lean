-- relation: resolves
import Mathlib
import Defs.Local

open Filter Bugeaud06

theorem relation :
    (∀ rate : ℕ → ℕ, Tendsto rate atTop atTop →
      ∃ m : ℕ → ℕ, StrictMono m ∧ (∀ n, 0 < m n) ∧
        (∀ᶠ n in atTop, (rate n + 1) * m n ≤ rate n * m (n + 1)) ∧
        ∀ ξ : ℝ, Irrational ξ →
          Dense (Set.range fun n => (↑(ξ * m n) : AddCircle (1 : ℝ)))) →
    ∃ m : ℕ → ℕ, StrictMono m ∧ IsGenuinelySublacunary m ∧
      ∀ ξ : ℝ, Irrational ξ →
        Dense (Set.range fun n => (↑(ξ * m n) : AddCircle (1 : ℝ))) := by
  intro h
  let rate (n : ℕ) : ℕ := ⌊Real.log (n : ℝ)⌋₊
  have hRate : Tendsto rate atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨m, hm, hpos, hstep, hdense⟩ := h rate hRate
  refine ⟨m, hm, ⟨1, by norm_num, ?_⟩, hdense⟩
  filter_upwards [hstep, tendsto_atTop.mp hRate 1] with n hn hn1
  have hRatePos : (0 : ℝ) < rate n := by exact_mod_cast (show 0 < rate n by omega)
  have hRateLog : (rate n : ℝ) ≤ Real.log n := Nat.floor_le (Real.log_natCast_nonneg n)
  have hmPos : (0 : ℝ) < m n := by exact_mod_cast hpos n
  have hnReal : ((rate n : ℝ) + 1) * m n ≤ (rate n : ℝ) * m (n + 1) := by
    exact_mod_cast hn
  have hratio : 1 + 1 / (rate n : ℝ) ≤ (m (n + 1) : ℝ) / m n := by
    apply (le_div_iff₀ hmPos).2
    have hsum : 1 + 1 / (rate n : ℝ) = ((rate n : ℝ) + 1) / (rate n : ℝ) := by
      rw [add_div, div_self hRatePos.ne']
    rw [hsum, div_mul_eq_mul_div, div_le_iff₀ hRatePos]
    simpa only [mul_comm (m (n + 1) : ℝ)] using hnReal
  have hrecip := one_div_le_one_div_of_le hRatePos hRateLog
  have hsum : 1 + 1 / Real.log n ≤ 1 + 1 / (rate n : ℝ) := by linarith
  exact hsum.trans hratio
