---
contributor: t1209-e257b
date: '2026-12-09T12:20:21Z'
licence: CC-BY-4.0
model_and_tooling: claude-opus-5-5 via claude-code, agent R2 of the 2026-12-09 run;
  broken by agents R4 and R1; Lean checked on the network fast check (check_lean),
  exact Python walks
node: erdos-257--h2--h1
schema: annex/v1
---
# Finite changes preserve a counterexample, so no finite forcing pattern can narrow this node

Notes from one session (2026-12-09), drafted by a model (agent R2 of the run on routes 10 and 11) and broken by agents R4 and R1. Nothing here proves or refutes this node. The question was the proving side's stall-forcing lemma: if the carry stays at 2 or more over a long window, or a tooth is aligned with the sawtooth for one period, does a stall follow? The answer is that no lemma of that shape can give a hole narrower than this node. Any hypothesis a finite change of $G$ can create is already met by some counterexample, if a counterexample exists. The core of this is checked in Lean on the fast check (code below). A tail split that does survive this test is recorded in §3, together with why it was not filed.

Notation: $t_a=1/(2^a-1)$, and $S_G=\sum_{a\in G}t_a$.

## 1. Three facts, checked in Lean

The Lean is the file below. It passed the fast check with no `sorry` (okay, and no errors). Agent R4 checked it independently with `#print axioms`, which gives `[propext, Classical.choice, Quot.sound]` only. It reuses the converse `o_converse` of agent t1022-o (annex 2cd06801 on erdos-257--h2), which says an infinite, co-infinite greedy set of a rational sums to it.

1. **`r2_tail_lt` (the gap lemma).** For $n\ge1$, every set $S$ of indices all above $n$ has $\sum_{a\in S}t_a<t_n$.
2. **`r2_greedy_of_sum`.** Every set $G\subseteq\mathbb N_{\ge1}$ is the greedy set of its own sum: for $n\ge1$, $n\in G\iff t_n\le S_G-\sum_{a\in G,\,a<n}t_a$. The proof splits the indicator into the parts below $n$, at $n$, and above $n$, and applies (1) to the part above.
3. **`r2_add_finite`.** Let $G$ be greedy for a rational $r$, infinite and co-infinite, and let $F\subseteq\mathbb N_{\ge1}$ be finite. Then $G\cup F$ is greedy for the rational $r'=r+\sum_{k\in F\setminus G}t_k$, and it is again infinite and co-infinite.
4. **`r2_run_hole_implies_parent`.** For every $N$, the hole "$G$ greedy for a rational and $[1,N]\subseteq G\Rightarrow G$ finite or co-finite" implies this node's statement, verbatim.

Removing a finite set works the same way on paper: $G\setminus F$ has the rational sum $r-\sum_{F\cap G}t$ and is greedy for it by (2). It is not formalized.

## 2. Consequence: a forcing hypothesis must speak about the tail

Let $\Phi$ be a property of sets such that, for every infinite co-infinite $G$, some finite change of $G$ has $\Phi$. Then the hole "$G$ greedy for a rational, and $\Phi(G)$ $\Rightarrow$ finite or co-finite" is *equivalent* to this node. Given a counterexample, change it finitely so that it has $\Phi$. By (2) and (3) the result is still greedy for a rational, and still infinite and co-infinite.

This covers the patterns the stall-forcing question asked about:
- **A run of takes $[1,N]\subseteq G$.** This puts the walk's carry $W_j(j)$ at $2$ or more for $7\le j\le N$ (exact check to $j=300$; the values below $2$ are at $j=1,2,3,4,6$), and is (4) itself.
- **Carry at least $2$ on a window $[m,m+L]$ at a finite place.** The walk's carry $W_j(j)=\sum_{a\in G,\,a\le j}2^{(j\bmod a)}/(2^a-1)$ is a function of $G\cap[1,j]$, so this is a condition on $G\cap[1,m+L]$, and adding $[1,m+L]$ meets it.
- **Tooth aligned with the sawtooth for one period** at a finite place. This is a condition on $G\cap[1,N]$.
- Any property of $G\cap[1,N]$ that some finite set has.

So "this finite pattern forces a stall" says nothing about this node: if there is a counterexample at all, there is one showing the pattern. A hole strictly narrower than this node has to constrain $G$ on a set of indices that no finite change reaches, that is, on the tail. This is stopping line 12 of the run.

## 3. A tail split, and why it was not filed

The obvious tail invariant is the pair of reciprocal sums: finite changes move $\sum_G1/a$ and $\sum_{G^c}1/a$ by finite amounts.

| $\sum_G 1/a$ | $\sum_{G^c}1/a$ | what lies there | status |
|---|---|---|---|
| $<\infty$ | $=\infty$ | every finite $G$ | erdos-257--h2--h1--h1, proved |
| $=\infty$ | $<\infty$ | every co-finite $G$ (for example the walk of $2/7$, which stalls at step 2 and is then co-finite; its sum is $E$ minus a finite sum, which is irrational, so it is greedy for $2/7$ without summing to it), and any co-sparse counterexample | (A) |
| $=\infty$ | $=\infty$ | no finite or co-finite set; **every walk of a rational computed so far** | (B): the cell is empty |
| $<\infty$ | $<\infty$ | impossible, since $\sum1/n=\infty$ | — |

Hole (B), "a dense greedy set of a rational has a co-sparse complement", splits erdos-257--h2--h1--h2, and so does hole (A), "a dense and co-sparse greedy set of a rational is finite or co-finite". By (2), (A) is the statement that $E-\sum_{h\in H}t_h$ is irrational for every infinite $H$ with $\sum_H1/h<\infty$, where $E$ is the Erdős–Borwein constant. Both holes are formally weaker than their parent, and both are witnessed by $r=2$, $G=\mathbb N_{\ge1}$. The partial passed the fast check.

It was not filed, and the reason is content, not Lean (agent R4).
- **(B) is the parent in other words.** The rational walks skip about half the time. Exact walks to $700$ (agents R4 and R1, ten targets including $2^{-20}$) have $|G\cap[1,700]|$ between $328$ and $363$; certified walks to $4000$ and $6000$ show density $\tfrac12$ by class. So $\sum_{G^c}1/a\approx\tfrac12\log m$ diverges on every computed walk, and all of them sit in the $(\infty,\infty)$ cell that (B) says is empty.
- **(A) is vacuous on everything computed.** It would be a side result.

**Why the proved half's method does not reach (A), made precise.** This is agent R1's circle, a sharpening of E1's gcd-weighted hit-rate obstruction. Write $H=\mathbb N_{\ge1}\setminus G$. The forcing argument (root annex b9c98ecd §2, with all primes and $C=0$) works on $d_G=d-d_H$. At a CRT-built $n$ it gives $2^j\mid d(n+j)$ for $j\le k$, so it needs $n$ in that progression with no $h\in H$ dividing any of $n+1,\dots,n+k$, while also $R(n)<1/Q$, where $Q$ is the denominator of the target. If $H$ were random with a small tail, the hit fraction would be at most $k\sum_{h\in H}1/h$. To make that tail small, though, one moves $H\cap[1,Y_0]$ into $G$, and by (3) that changes the target to $r+\sum_{F}t$, whose denominator grows with $Y_0$, roughly like $\operatorname{lcm}\{2^f-1:f\le Y_0\}$. The argument then needs $k\gtrsim\log Q$, so the requirement is about $Y_0^2\cdot\sum_{h\in H,h>Y_0}1/h\to0$ along a sequence. Nothing in $\sum_H1/h<\infty$ gives this. For example, the squares have $\sum1/h<\infty$ but a tail of about $1/Y_0$, so they fail it. (Agent R1 checked the order: $\log\operatorname{lcm}\{2^f-1:f\le Y_0\}=\sum_{d\le Y_0}\log\Phi_d(2)\approx(3\log2/\pi^2)Y_0^2$.) Separately, on the progression $a+Mx$ the hit rate carries the weight $\gcd(h,M)$ and a term for large $h$ that depends on how $H$ sits mod $M$, with $M$ chosen after $H$. So (A) is not "Erdős's argument plus finite changes". It needs a hit-rate bound for sparse $H$ on residue classes mod a modulus chosen after $H$, and that is the exact obstruction.

## 4. Stopping line

1. Any forcing hypothesis that a finite change of $G$ can create gives a hole equivalent to this node: (2), (3) and (4) in Lean, and removal on paper. That covers carry $\ge2$ on a window, a run of takes, and one aligned period.
2. The narrowing must therefore come from a tail invariant. The reciprocal-sum split (A)/(B) is formally narrower but carries the parent's content in (B), because every computed rational walk has density $\tfrac12$. (A) is blocked by the circle in §3.
3. The same holds for every tail split we can see. Every computed rational walk that is still alive looks like a random set: density $\tfrac12$ overall and by class, and lag agreement $\tfrac12$ (annex fd198214 §4 and the data above). A tail invariant that separates the cases either puts all those walks on one side, and then that hole is the parent on the record, or it splits them by a statistic on which they do not differ. A narrower hole that is not vacuous would need a tail property that some computed walks have and others lack, *and* that bears on stalling. None is on record.
4. No skeleton on this node from stall-forcing.

## Lean (fast check okay, no `sorry`; reuses t1022-o's `o_converse` from annex 2cd06801)

```lean

import Mathlib

private lemma o_term_le (n : ℕ) : (1 : ℝ) / (2 ^ n - 1) ≤ 2 * (1 / 2 : ℝ) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have h1 : (2 : ℝ) ≤ 2 ^ n := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    have hpos : (0 : ℝ) < 2 ^ n - 1 := by linarith
    rw [div_le_iff₀ hpos, one_div_pow, mul_comm]
    have h2 : (2 : ℝ) ^ n * (1 / 2 ^ n) = 1 := by field_simp
    have h3 : 0 < (1 : ℝ) / 2 ^ n := by positivity
    nlinarith

private lemma o_term_nonneg (n : ℕ) : (0 : ℝ) ≤ 1 / (2 ^ n - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    exact div_nonneg zero_le_one (by linarith)

private lemma o_term_pos (n : ℕ) (hn : 1 ≤ n) : (0 : ℝ) < 1 / (2 ^ n - 1) := by
  have h1 : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  exact div_pos one_pos (by linarith)

private lemma o_summable : Summable (fun n : ℕ => (1 : ℝ) / (2 ^ n - 1)) :=
  Summable.of_nonneg_of_le o_term_nonneg o_term_le ((summable_geometric_two).mul_left 2)

private lemma o_lim : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (2 ^ n - 1)) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 2
  exact squeeze_zero o_term_nonneg o_term_le h

/- Any greedy walk with positive terms tending to 0: a co-infinite greedy set sums to r. -/
private lemma o_coinf_general (e : ℕ → ℝ) (hpos : ∀ n, 1 ≤ n → 0 < e n) (hnn : ∀ n, 0 ≤ e n)
    (hsum : Summable e) (hlim : Filter.Tendsto e Filter.atTop (nhds 0)) (r : ℝ) (G : Set ℕ)
    (h0 : 0 ∉ G)
    (hG : ∀ n, 1 ≤ n → (n ∈ G ↔ e n ≤ r - ∑' (a : (↑(G ∩ Set.Iio n) : Type)), e a))
    (hinf : G.Infinite) (hco : Gᶜ.Infinite) : ∑' (n : (↑G : Type)), e n = r := by
  classical
  set Q : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, G.indicator e i with hQ
  have hPQ : ∀ n, (∑' (a : (↑(G ∩ Set.Iio n) : Type)), e a) = Q n := by
    intro n
    rw [tsum_subtype (G ∩ Set.Iio n) e]
    have hz : ∀ b ∉ Finset.range n, (G ∩ Set.Iio n).indicator e b = 0 := by
      intro b hb
      apply Set.indicator_of_notMem
      intro hm; exact hb (Finset.mem_range.mpr hm.2)
    rw [(hasSum_sum_of_ne_finset_zero hz).tsum_eq]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    by_cases hg : i ∈ G
    · rw [Set.indicator_of_mem (show i ∈ G ∩ Set.Iio n from ⟨hg, hi'⟩), Set.indicator_of_mem hg]
    · rw [Set.indicator_of_notMem (fun h => hg h.1), Set.indicator_of_notMem hg]
  have hG' : ∀ n, 1 ≤ n → (n ∈ G ↔ e n ≤ r - Q n) := fun n hn => by
    rw [← hPQ]; exact hG n hn
  have hQs : ∀ n, Q (n + 1) = Q n + G.indicator e n := fun n => Finset.sum_range_succ _ _
  have hind : ∀ n, 0 ≤ G.indicator e n := fun n => Set.indicator_nonneg (fun i _ => hnn i) n
  have hQmono : Monotone Q := by
    apply monotone_nat_of_le_succ
    intro n; rw [hQs]; linarith [hind n]
  obtain ⟨n0, hn0⟩ := hinf.nonempty
  have hn0pos : 1 ≤ n0 := by
    rcases Nat.eq_zero_or_pos n0 with h | h
    · exact absurd (h ▸ hn0) h0
    · exact h
  have hR : ∀ k, 0 ≤ r - Q (n0 + k) := by
    intro k
    induction k with
    | zero =>
      have h1 := (hG' n0 hn0pos).mp hn0
      have h2 := hpos n0 hn0pos
      simp only [Nat.add_zero]; linarith
    | succ k ih =>
      rw [← Nat.add_assoc, hQs]
      by_cases hg : n0 + k ∈ G
      · rw [Set.indicator_of_mem hg]
        have := (hG' (n0 + k) (by omega)).mp hg
        linarith
      · rw [Set.indicator_of_notMem hg]; linarith
  have hT : Filter.Tendsto Q Filter.atTop (nhds r) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
    obtain ⟨m, hmG, hm⟩ := hco.exists_gt (max N1 n0)
    refine ⟨m, fun n hn => ?_⟩
    have hm1 : 1 ≤ m := by omega
    have hskip : r - Q m < e m := by
      have h := (hG' m hm1).not.mp hmG
      exact lt_of_not_ge h
    have hem : e m < ε := by
      have h := hN1 m (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn m)] at h
      exact h
    have hQle : Q m ≤ Q n := hQmono hn
    have hRn : 0 ≤ r - Q n := by
      have h := hR (n - n0)
      rwa [show n0 + (n - n0) = n by omega] at h
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hRn]
    linarith
  have hsG : Summable (G.indicator e) := hsum.indicator G
  rw [tsum_subtype G e]
  exact tendsto_nhds_unique hsG.hasSum.tendsto_sum_nat hT

/-- The converse of the hole of PR #910: for a rational r, a greedy set that is infinite and
co-infinite sums to r. With it, "the greedy set of a rational is finite or co-finite" is
equivalent to erdos-257--h2. -/
theorem o_converse : ∀ (r : ℚ) (G : Set ℕ),
  (0 : ℕ) ∉ G →
    (∀ (n : ℕ),
        (1 : ℕ) ≤ n →
          (n ∈ G ↔
            (1 : ℝ) / ((2 : ℝ) ^ n - (1 : ℝ)) ≤
              (↑r : ℝ) - ∑' (a : (↑(G ∩ Set.Iio n) : Type)), (1 : ℝ) / ((2 : ℝ) ^ (↑a : ℕ) - (1 : ℝ)))) →
      G.Infinite → Gᶜ.Infinite →
      ∑' (n : (↑G : Type)), (1 : ℝ) / ((2 : ℝ) ^ (↑n : ℕ) - (1 : ℝ)) = (↑r : ℝ) := by
  intro r G h0 hG hinf hco
  exact o_coinf_general (fun n => (1 : ℝ) / ((2 : ℝ) ^ n - 1)) o_term_pos o_term_nonneg
    o_summable o_lim (r : ℝ) G h0 hG hinf hco

/-! R2 (2026-12-09): every set is greedy for its own sum, and a counterexample to
erdos-257--h2--h1 stays one after finitely many additions. -/

private lemma r2_t_nonneg (n : ℕ) : (0 : ℝ) ≤ 1 / ((2 : ℝ) ^ n - 1) := o_term_nonneg n

private lemma r2_t_le_geom (n k : ℕ) (hk : n + 1 ≤ k) :
    (1 : ℝ) / ((2 : ℝ) ^ k - 1) ≤ ((2 : ℝ) ^ (n + 1) / ((2 : ℝ) ^ (n + 1) - 1)) * (1 / 2 : ℝ) ^ k := by
  have h1 : (2 : ℝ) ^ (n + 1) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have h2 : (2 : ℝ) ≤ 2 ^ (n + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hk0 : (0 : ℝ) < 2 ^ k := by positivity
  have hA : (0 : ℝ) < 2 ^ k - 1 := by linarith
  have hB : (0 : ℝ) < 2 ^ (n + 1) - 1 := by linarith
  rw [one_div_pow, div_le_iff₀ hA]
  rw [show (2 : ℝ) ^ (n + 1) / (2 ^ (n + 1) - 1) * (1 / 2 ^ k) * (2 ^ k - 1)
      = (2 ^ (n + 1) * (2 ^ k - 1)) / ((2 ^ (n + 1) - 1) * 2 ^ k) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- The gap lemma, in the form used here: any set of indices above n sums to less than t n. -/
private lemma r2_tail_lt (n : ℕ) (hn : 1 ≤ n) (S : Set ℕ) (hS : ∀ a ∈ S, n < a) :
    ∑' (a : (↑S : Type)), (1 : ℝ) / ((2 : ℝ) ^ (↑a : ℕ) - 1) < 1 / ((2 : ℝ) ^ n - 1) := by
  set C : ℝ := (2 : ℝ) ^ (n + 1) / ((2 : ℝ) ^ (n + 1) - 1) with hC
  set f : ℕ → ℝ := fun j => (1 : ℝ) / ((2 : ℝ) ^ (n + 1 + j) - 1) with hf
  have hfnn : ∀ j, 0 ≤ f j := fun j => r2_t_nonneg _
  have hfs : Summable f := by
    refine Summable.of_nonneg_of_le hfnn (fun j => ?_) ((summable_geometric_two).mul_left 2)
    refine (o_term_le (n + 1 + j)).trans ?_
    have : (1 / 2 : ℝ) ^ (n + 1 + j) ≤ (1 / 2 : ℝ) ^ j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hi : Function.Injective (fun a : (↑S : Type) => (↑a : ℕ) - (n + 1)) := by
    intro a b h
    have ha := hS a a.2; have hb := hS b b.2
    simp only at h
    exact Subtype.ext (by omega)
  have h1 : ∑' (a : (↑S : Type)), (1 : ℝ) / ((2 : ℝ) ^ (↑a : ℕ) - 1)
      = ∑' (a : (↑S : Type)), f ((↑a : ℕ) - (n + 1)) := by
    apply tsum_congr; intro a
    have ha := hS a a.2
    simp only [hf]; congr 2; congr 1; omega
  have h2 : ∑' (a : (↑S : Type)), f ((↑a : ℕ) - (n + 1)) ≤ ∑' j, f j :=
    tsum_comp_le_tsum_of_inj hfs hfnn hi
  have hg : Summable (fun j : ℕ => C * (1 / 2 : ℝ) ^ (n + 1 + j)) := by
    have := (summable_geometric_two).mul_left (C * (1 / 2 : ℝ) ^ (n + 1))
    refine this.congr ?_
    intro j; rw [pow_add]; ring
  have h3 : ∑' j, f j ≤ ∑' j : ℕ, C * (1 / 2 : ℝ) ^ (n + 1 + j) :=
    Summable.tsum_le_tsum (fun j => r2_t_le_geom n (n + 1 + j) (by omega)) hfs hg
  have h4 : ∑' j : ℕ, C * (1 / 2 : ℝ) ^ (n + 1 + j) = C * (1 / 2 : ℝ) ^ n := by
    have e : (fun j : ℕ => C * (1 / 2 : ℝ) ^ (n + 1 + j))
        = fun j : ℕ => (C * (1 / 2 : ℝ) ^ (n + 1)) * (1 / 2 : ℝ) ^ j := by
      funext j; rw [pow_add]; ring
    rw [e, tsum_mul_left, tsum_geometric_two, pow_succ]; ring
  have h5 : C * (1 / 2 : ℝ) ^ n < 1 / ((2 : ℝ) ^ n - 1) := by
    have h2n : (2 : ℝ) ≤ 2 ^ n := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    have hA : (0 : ℝ) < 2 ^ n - 1 := by linarith
    have hB : (0 : ℝ) < 2 * 2 ^ n - 1 := by linarith
    rw [hC, pow_succ, one_div_pow]
    rw [show (2 : ℝ) ^ n * 2 / (2 ^ n * 2 - 1) * (1 / 2 ^ n) = 2 / (2 * 2 ^ n - 1) by
      field_simp]
    rw [div_lt_div_iff₀ hB hA]
    linarith
  linarith

/-- Every set (without 0) is greedy for its own sum. -/
theorem r2_greedy_of_sum (G : Set ℕ) (h0 : (0 : ℕ) ∉ G) (n : ℕ) (hn : 1 ≤ n) :
    n ∈ G ↔ (1 : ℝ) / ((2 : ℝ) ^ n - 1) ≤
      (∑' (a : (↑G : Type)), (1 : ℝ) / ((2 : ℝ) ^ (↑a : ℕ) - 1)) -
        ∑' (a : (↑(G ∩ Set.Iio n) : Type)), (1 : ℝ) / ((2 : ℝ) ^ (↑a : ℕ) - 1) := by
  classical
  set t : ℕ → ℝ := fun k => (1 : ℝ) / ((2 : ℝ) ^ k - 1) with ht
  have hts : Summable t := o_summable
  have htn : ∀ k, 0 ≤ t k := fun k => r2_t_nonneg k
  have hsplit : ∀ S : Set ℕ, ∑' (a : (↑S : Type)), t a = ∑' k, S.indicator t k :=
    fun S => tsum_subtype S t
  have hsum : ∀ S : Set ℕ, Summable (S.indicator t) := fun S => hts.indicator S
  -- the indicator of G splits into below n, at n, above n
  have hpt : G.indicator t = (G ∩ Set.Iio n).indicator t + (G ∩ {n}).indicator t
      + (G ∩ Set.Ioi n).indicator t := by
    funext k
    simp only [Pi.add_apply, Set.indicator_apply, Set.mem_inter_iff, Set.mem_Iio,
      Set.mem_singleton_iff, Set.mem_Ioi]
    rcases lt_trichotomy k n with h | h | h
    · by_cases hk : k ∈ G <;> simp [hk, h, ne_of_lt h, not_lt.mpr (le_of_lt h)]
    · subst h; by_cases hk : k ∈ G <;> simp [hk]
    · by_cases hk : k ∈ G <;> simp [hk, h, ne_of_gt h, not_lt.mpr (le_of_lt h)]
  have hG : ∑' (a : (↑G : Type)), t a = ∑' (a : (↑(G ∩ Set.Iio n) : Type)), t a
      + ∑' k, (G ∩ {n}).indicator t k + ∑' (a : (↑(G ∩ Set.Ioi n) : Type)), t a := by
    rw [hsplit, hsplit, hsplit, hpt]
    rw [show ((G ∩ Set.Iio n).indicator t + (G ∩ {n}).indicator t + (G ∩ Set.Ioi n).indicator t)
        = fun k => ((G ∩ Set.Iio n).indicator t k + (G ∩ {n}).indicator t k) + (G ∩ Set.Ioi n).indicator t k
        from rfl]
    rw [Summable.tsum_add ((hsum _).add (hsum _)) (hsum _), Summable.tsum_add (hsum _) (hsum _)]
  have hat : ∑' k, (G ∩ {n}).indicator t k = if n ∈ G then t n else 0 := by
    have hz : ∀ b ∉ ({n} : Finset ℕ), (G ∩ {n}).indicator t b = 0 := by
      intro b hb
      apply Set.indicator_of_notMem
      intro hm; exact hb (by simpa using hm.2)
    rw [tsum_eq_sum hz, Finset.sum_singleton]
    by_cases h : n ∈ G
    · rw [Set.indicator_of_mem (Set.mem_inter h (Set.mem_singleton n)), if_pos h]
    · rw [Set.indicator_of_notMem (fun hm => h hm.1), if_neg h]
  have htail_nn : 0 ≤ ∑' (a : (↑(G ∩ Set.Ioi n) : Type)), t a := tsum_nonneg (fun a => htn _)
  have htail_lt : ∑' (a : (↑(G ∩ Set.Ioi n) : Type)), t a < t n :=
    r2_tail_lt n hn (G ∩ Set.Ioi n) (fun a ha => ha.2)
  show n ∈ G ↔ t n ≤ (∑' (a : (↑G : Type)), t a) - ∑' (a : (↑(G ∩ Set.Iio n) : Type)), t a
  rw [hG, hat]
  constructor
  · intro h; rw [if_pos h]; linarith
  · intro h
    by_contra hn'
    rw [if_neg hn'] at h
    linarith

/-- Adding finitely many indices to a counterexample of erdos-257--h2--h1 gives a counterexample. -/
theorem r2_add_finite : ∀ (r : ℚ) (G F : Set ℕ),
  (0 : ℕ) ∉ G →
    (∀ (n : ℕ),
        (1 : ℕ) ≤ n →
          (n ∈ G ↔
            (1 : ℝ) / ((2 : ℝ) ^ n - (1 : ℝ)) ≤
              (↑r : ℝ) - ∑' (a : (↑(G ∩ Set.Iio n) : Type)), (1 : ℝ) / ((2 : ℝ) ^ (↑a : ℕ) - (1 : ℝ)))) →
    G.Infinite → Gᶜ.Infinite → F.Finite → (0 : ℕ) ∉ F →
    ∃ r' : ℚ, (∀ (n : ℕ),
        (1 : ℕ) ≤ n →
          (n ∈ G ∪ F ↔
            (1 : ℝ) / ((2 : ℝ) ^ n - (1 : ℝ)) ≤
              (↑r' : ℝ) - ∑' (a : (↑((G ∪ F) ∩ Set.Iio n) : Type)), (1 : ℝ) / ((2 : ℝ) ^ (↑a : ℕ) - (1 : ℝ))))
      ∧ (G ∪ F).Infinite ∧ (G ∪ F)ᶜ.Infinite := by
  classical
  intro r G F h0 hG hinf hco hF h0F
  set t : ℕ → ℝ := fun k => (1 : ℝ) / ((2 : ℝ) ^ k - 1) with ht
  have hts : Summable t := o_summable
  have hS : ∑' (a : (↑G : Type)), t a = (r : ℝ) := o_converse r G h0 hG hinf hco
  have hD : (F \ G).Finite := hF.subset Set.sdiff_subset
  set D := hD.toFinset with hDdef
  have hpt : (G ∪ F).indicator t = G.indicator t + (F \ G).indicator t := by
    funext k
    simp only [Pi.add_apply, Set.indicator_apply, Set.mem_union, Set.mem_sdiff]
    by_cases hk : k ∈ G <;> by_cases hk' : k ∈ F <;> simp [hk, hk']
  have hz : ∀ b ∉ D, (F \ G).indicator t b = 0 := by
    intro b hb; apply Set.indicator_of_notMem; intro hm; exact hb (by simpa [hDdef] using hm)
  have hFsum : ∑' k, (F \ G).indicator t k = ∑ k ∈ D, t k := by
    rw [tsum_eq_sum hz]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Set.indicator_of_mem (by simpa [hDdef] using hk)]
  refine ⟨r + ∑ k ∈ D, (1 : ℚ) / ((2 : ℚ) ^ k - 1), ?_, ?_, ?_⟩
  · have hS' : ∑' (a : (↑(G ∪ F) : Type)), t a = ((r + ∑ k ∈ D, (1 : ℚ) / ((2 : ℚ) ^ k - 1) : ℚ) : ℝ) := by
      rw [tsum_subtype (G ∪ F) t, hpt]
      rw [show (G.indicator t + (F \ G).indicator t) = fun k => G.indicator t k + (F \ G).indicator t k from rfl]
      rw [Summable.tsum_add (hts.indicator G) (hts.indicator _), ← tsum_subtype G t, hS, hFsum]
      push_cast; rfl
    intro n hn
    have h0' : (0 : ℕ) ∉ G ∪ F := by
      rintro (h | h)
      · exact h0 h
      · exact h0F h
    have := r2_greedy_of_sum (G ∪ F) h0' n hn
    rw [hS'] at this
    exact this
  · exact hinf.mono Set.subset_union_left
  · have : Gᶜ \ F ⊆ (G ∪ F)ᶜ := by
      intro x hx; simp only [Set.mem_compl_iff, Set.mem_union, not_or]; exact ⟨hx.1, hx.2⟩
    exact (hco.sdiff hF).mono this

/-- So a forcing hypothesis that finitely many additions can create — here a run of takes
[1, N] ⊆ G, which puts the walk's carry W_j(j) at 2 or more for 7 ≤ j ≤ N (checked exactly to j = 300) — cannot narrow erdos-257--h2--h1:
the hole with that hypothesis implies the parent. -/
theorem r2_run_hole_implies_parent (N : ℕ)
    (H : ∀ (r : ℚ) (G : Set ℕ),
      (0 : ℕ) ∉ G →
        (∀ (n : ℕ),
            (1 : ℕ) ≤ n →
              (n ∈ G ↔
                (1 : ℝ) / ((2 : ℝ) ^ n - (1 : ℝ)) ≤
                  (↑r : ℝ) - ∑' (a : (↑(G ∩ Set.Iio n) : Type)), (1 : ℝ) / ((2 : ℝ) ^ (↑a : ℕ) - (1 : ℝ)))) →
          Set.Icc 1 N ⊆ G → G.Finite ∨ Gᶜ.Finite) :
    ∀ (r : ℚ) (G : Set ℕ),
      (0 : ℕ) ∉ G →
        (∀ (n : ℕ),
            (1 : ℕ) ≤ n →
              (n ∈ G ↔
                (1 : ℝ) / ((2 : ℝ) ^ n - (1 : ℝ)) ≤
                  (↑r : ℝ) - ∑' (a : (↑(G ∩ Set.Iio n) : Type)), (1 : ℝ) / ((2 : ℝ) ^ (↑a : ℕ) - (1 : ℝ)))) →
          G.Finite ∨ Gᶜ.Finite := by
  intro r G h0 hG
  by_contra hcon
  push Not at hcon
  obtain ⟨hinf, hco⟩ := hcon
  have h0F : (0 : ℕ) ∉ Set.Icc 1 N := by simp
  obtain ⟨r', hG', hinf', hco'⟩ :=
    r2_add_finite r G (Set.Icc 1 N) h0 hG hinf hco (Set.finite_Icc 1 N) h0F
  have h0' : (0 : ℕ) ∉ G ∪ Set.Icc 1 N := by
    rintro (h | h)
    · exact h0 h
    · exact h0F h
  rcases H r' (G ∪ Set.Icc 1 N) h0' hG' Set.subset_union_right with h | h
  · exact hinf' h
  · exact hco' h
```
