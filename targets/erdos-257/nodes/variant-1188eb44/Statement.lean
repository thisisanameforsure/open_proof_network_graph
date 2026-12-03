import Mathlib
import Nodes.«variant-1188eb44».Context

/-- Erdős 257 for every infinite `A` with convergent `∑_{n ∈ A} 1/n`, without the pairwise
coprimality of the 1968 theorem. P. Erdős, *On the irrationality of certain series*, Math.
Student 36 (1968), 222–226, proves the pairwise coprime case and says (p. 226) that coprimality
can be dropped by "more complicated arguments" whose details he does not give. W. K. Cook,
*Reciprocal Mersenne Subseries* (github.com/wcook04/plectis-erdos; not refereed; announced at
erdosproblems.com/forum/thread/257 on 11 September 2026), prints a proof at every integer base
and links a Lean proof of it. Here the base is 2. If `0 ∈ A`, its terms in both sums are
`1/0 = 0` in Lean, so the statement is the one for the positive elements of `A`. -/
theorem Opn.erdos_257_summable :
    ∀ A : Set ℕ, A.Infinite →
      Summable (fun n : A => (1 : ℝ) / n.1) →
      Irrational (∑' n : A, (1 : ℝ) / (2 ^ n.1 - 1)) := by
  sorry
