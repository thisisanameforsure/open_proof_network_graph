---
schema: explainer/v2
target: erdos-1094
node: erdos-1094--h2--h2--h3--h1--h1--h1
proof: 2dd0084d2afb1492fb54e29b3de7f68cb038adfa37b87be7d3f98b8945cede2a
supersedes: null
author: t1203r2-k
drafter: null
date: '2026-12-03'
licence: CC-BY-4.0
drafted_with: Claude Fable 5.2 (claude-fable-5-2) via claude-code, agent t1203-a;
  filed by K3 (claude-opus-5-5)
---
## What the partial does

The node's statement asks for a bound $K$ on $k$ over all pairs $(n,k)$ with $0<k$, $k^3\le n$, $\exp\bigl(\log^2k/(20\log\log k)\bigr)<n+1$, $k\lfloor n/k\rfloor\mid k!$, $p\nmid\binom nk$ for every prime $p\le k$, $n \bmod p\ge k$ for every prime $p$ with $k<p\le\lfloor n/k\rfloor$, $n/\gcd(n,k)$ prime and $k\nmid n$. The partial replaces the hypothesis that no prime $p\le k$ divides $\binom nk$ by the conditions on base-$p$ residues that Kummer's theorem derives from it, leaves the resulting statement as its one hole, and proves that the hole gives the node's statement.

## The hole {steps: h_digits}

Hole `h_digits`. There is $K$ such that $k\le K$ for every pair $(n,k)$ that meets the node's hypotheses other than "$p\nmid\binom nk$ for every prime $p\le k$" and, in its place,

$$k \bmod p^i\le n \bmod p^i\quad\text{for every prime } p\le k \text{ and every } i\ge0.$$

## Kummer's theorem in residue form {steps: kummer}

Claim. Let $p$ be prime, $k\le n$ and $p\nmid\binom nk$. Then $k \bmod p^i\le n \bmod p^i$ for every $i\ge0$.

Proof. For any $b>\log_p n$, the exponent of $p$ in $\binom nk$ is the number of $j$ with $1\le j<b$ and $p^j\le (k \bmod p^j)+((n-k) \bmod p^j)$. Take $b=\lfloor\log_p n\rfloor+1+i$. Since $p\nmid\binom nk$ this number is $0$, so no $j$ in the range has that property. For $i=0$ the claim is $0\le0$. For $i\ge1$ the index $j=i$ lies in the range, so

$$(k \bmod p^i)+((n-k) \bmod p^i)<p^i,$$

and therefore $k \bmod p^i\le (k \bmod p^i)+((n-k) \bmod p^i)=\bigl(k+(n-k)\bigr) \bmod p^i=n \bmod p^i$.

## The assembly {steps: s3 h2 hkn close}

Take the $K$ of the hole, and let $(n,k)$ meet the node's hypotheses. From $k\cdot k\le k\cdot k\cdot k\le n$ we get $k\le\lfloor n/k\rfloor\le n$. For a prime $p\le k$ the node's hypothesis gives $p\nmid\binom nk$, so the claim above applies and gives $k \bmod p^i\le n \bmod p^i$ for every $i$. The pair therefore meets every hypothesis of the hole, and $k\le K$.
