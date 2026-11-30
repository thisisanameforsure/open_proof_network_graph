import Mathlib
import Defs.ListColouring
import Defs.ChoiceNumber
import Nodes.«variant-f5d79df0».Context

/-! The choice number and the predicate agree. The Introduction of N. Alon, "Choice numbers of
graphs: a probabilistic approach" (Combin. Probab. Comput. 1 (1992), 107–114) defines the choice
number `ch(G)` as the least `k` for which `G` is `k`-choosable. The statements of this target
never mention `ch`: they write "`ch(G) ≤ x`" as "`G` is `k`-choosable for some `k ≤ x`" and
"`ch(G) > x`" as "every `k` for which `G` is `k`-choosable exceeds `x`". This statement is the
bridge to the target's `Opn.choiceNumber`, which takes values in `ℕ∞` (`⊤` when no `k` works):
for every graph `G` (on any vertex type `V : Type`, which covers every graph of this target)
and every natural number `k`, `ch(G) ≤ k` holds exactly
when `G` is `k`-choosable. It stands beside the root of Erdős problem 753, which does not use
it. -/

theorem Opn.choiceNumber_le_iff :
    ∀ (V : Type) (G : SimpleGraph V) (k : ℕ),
      Opn.choiceNumber G ≤ (k : ℕ∞) ↔ Opn.IsChoosable G k := by
  sorry
