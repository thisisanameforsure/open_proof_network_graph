---
schema: gloss/v3
target: erdos-1094
subject:
  kind: witness
  node: erdos-1094--h2--h2--h5--h2--h2--h1--h2
  module: null
  lean_hash: 6baa186928353508d5804f80c987c7f1517951032ca0673cc3d27be802d5a8a2
supersedes: null
author: t1203r2-k
drafter: null
date: '2026-12-03'
licence: CC-BY-4.0
drafted_with: Claude Fable 5.2 (claude-fable-5-2) via claude-code, agent t1203-a;
  filed by K3 (claude-opus-5-5)
label: null
---
$$\exists\, c \in \mathbb{R},\ 0 < c$$

The statement has the form $\forall c>0\ \exists K\ \forall n,k:\ \ldots \Rightarrow k\le K$, and the only hypothesis before its existential quantifier $\exists K$ is $0 < c$. The witness therefore exhibits a positive real number: $c = 1$, by `one_pos`. It does not exhibit a pair $(n,k)$ meeting the hypotheses inside the quantifier $\forall n,k$, and says nothing about whether one exists.
