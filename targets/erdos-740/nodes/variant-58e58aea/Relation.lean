-- relation: refutes
import Mathlib
import Defs.Local

open scoped Cardinal
open Erdos740

universe u_1

theorem relation :
    (∃ (V : Type u_1) (G : SimpleGraph V),
      ℵ₀ < G.chromaticCardinal ∧
        ∀ H : G.Subgraph,
          (∀ a b c : H.verts, H.coe.Adj a b → H.coe.Adj b c → H.coe.Adj a c → False) →
          H.coe.chromaticCardinal ≤ ℵ₀) →
    ¬ (∀ (V : Type u_1) (G : SimpleGraph V),
      ℵ₀ ≤ G.chromaticCardinal →
        ∀ (r : ℕ),
          ∃ (H : G.Subgraph), H.coe.chromaticCardinal = G.chromaticCardinal ∧
            NoShortOddCycle H.coe r) := by
  rintro ⟨V, G, hG, hSmall⟩ hRoot
  obtain ⟨H, hEq, hOdd⟩ := hRoot V G hG.le 3
  have hTriangleFree : ∀ a b c : H.verts, H.coe.Adj a b → H.coe.Adj b c → H.coe.Adj a c → False := by
    intro a b c hab hbc hac
    have hCycle : (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc
        (SimpleGraph.Walk.cons hac.symm SimpleGraph.Walk.nil))).IsCycle := by
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      refine ⟨?_, ?_⟩
      · simp [SimpleGraph.Walk.cons_isPath_iff, hbc.ne, hab.ne.symm, hac.ne.symm]
      · simp [hab.ne, hbc.ne, hac.ne, hab.ne.symm]
    have hThree := hOdd a _ hCycle ⟨1, rfl⟩
    simp at hThree
  have hLe := hSmall H hTriangleFree
  rw [hEq] at hLe
  exact (not_le_of_gt hG) hLe
