import Mathlib

theorem witness : ∃ A : Set ℕ, A.Infinite ∧ Summable (fun n : A => (1 : ℝ) / n.1) := by
  have hinj : Function.Injective (fun k : ℕ => 2 ^ k) := Nat.pow_right_injective le_rfl
  refine ⟨Set.range (fun k : ℕ => 2 ^ k), Set.infinite_range_of_injective hinj, ?_⟩
  rw [← (Equiv.ofInjective _ hinj).summable_iff]
  refine (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).congr ?_
  intro k
  simp [Function.comp, Equiv.ofInjective_apply]
