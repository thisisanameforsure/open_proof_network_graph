-- relation: partial
import Mathlib

theorem relation :
    {n : ℕ | (∃ m : ℕ, Nat.fib m = n) ∧ n.Prime}.Infinite →
      ∀ B : ℕ, {v : ℕ | (∃ n : ℕ, Nat.fib n = v) ∧ 1 < v ∧
        ∀ q : ℕ, q.Prime → q ≤ B → ¬q ∣ v}.Infinite := by
  intro h B
  apply Set.infinite_iff_exists_gt.mpr
  intro a
  obtain ⟨v, ⟨hvfib, hvprime⟩, hbound⟩ :=
    Set.infinite_iff_exists_gt.mp h (max a (B + 1))
  refine ⟨v, ⟨hvfib, ?_, ?_⟩, by omega⟩
  · have := hvprime.two_le
    omega
  · intro q hq hqB hqd
    have hqv : q = v := (Nat.dvd_prime_two_le hvprime hq.two_le).mp hqd
    omega
