-- relation: refutes
import Mathlib
import Defs.Local
open Erdos1111

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex. -/
theorem relation :
    (∀ k : ℕ, ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), G.CliqueFree 3 ∧
      G.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) ∧
      (∀ a : V, (G.induce ({a} : Set V)ᶜ).Colorable k) ∧
      ∀ A B : Set V, Erdos1111.Anticomplete G A B →
        (G.induce A).Colorable 6 ∨ (G.induce B).Colorable 6) → ¬ (∀ t c : ℕ, 1 ≤ t → 1 ≤ c → ∃ d : ℕ, 1 ≤ d ∧
      ∀ (V : Type*) [Finite V] (G : SimpleGraph V),
        (d : ℕ∞) ≤ G.chromaticNumber → G.CliqueFree t →
          ∃ A B : Set V, Anticomplete G A B ∧
            (c : ℕ∞) ≤ (G.induce A).chromaticNumber ∧
            (c : ℕ∞) ≤ (G.induce B).chromaticNumber) := by
  intro obstructions hall
  obtain ⟨d, _, hd⟩ := hall 3 7 (by decide) (by decide)
  obtain ⟨V, hV, H, hf, hχ, _, hs⟩ := obstructions d
  letI : Finite V := hV
  let e : ULift V ≃ V := Equiv.ulift
  let I := SimpleGraph.Iso.comap e H
  have hhigh : (d : ℕ∞) ≤ H.chromaticNumber := by rw [hχ]; exact_mod_cast Nat.le_succ d
  obtain ⟨A, B, hAB, ha, hb⟩ := hd _ (H.comap e) (hhigh.trans_eq (SimpleGraph.chromaticNumber_congr I).symm)
    (hf.comap I.toEmbedding.isContained)
  have hi : Erdos1111.Anticomplete H (e '' A) (e '' B) := by
    constructor
    · apply Set.disjoint_left.mpr
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
      exact Set.disjoint_left.mp hAB.1 ha (e.injective he ▸ hb)
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact hAB.2 a ha b hb
  have pull (X : Set (ULift V)) (h : (H.induce (e '' X)).Colorable 6) :
      ((H.comap e).induce X).Colorable 6 := by
    apply SimpleGraph.Colorable.of_hom _ h
    exact ⟨fun x => ⟨e x.val, x.val, x.property, rfl⟩, fun adj => adj⟩
  have exclude (X : Set (ULift V)) (hh : (7 : ℕ∞) ≤ ((H.comap e).induce X).chromaticNumber)
      (hc : (H.induce (e '' X)).Colorable 6) : False := by
    have bad : (7 : ℕ∞) ≤ 6 := hh.trans (SimpleGraph.chromaticNumber_le_iff_colorable.mpr (pull X hc))
    norm_cast at bad
  exact (hs _ _ hi).elim (exclude A ha) (exclude B hb)
