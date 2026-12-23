module

public import HodgeLean.Foundations.Library.Hurwitz.CoveringConjugacy

@[expose] public section

/-! # Lifting a based homeomorphism by the covering subgroup criterion -/
noncomputable section
namespace HodgeLean.Foundations.Library.Hurwitz
open FundamentalGroup

/-- The two subgroup inclusions produce an actual conjugacy of coverings,
with the prescribed point and the original projection square retained.
Source: Hatcher, Algebraic Topology, Propositions 1.33 and 1.34. -/
theorem covering_conjugacy_of_range_le
    {E F X Y : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    [PathConnectedSpace F] [LocallyPathConnectedSpace F]
    (p : C(E, X)) (q : C(F, Y)) (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (h : X ≃ₜ Y) (e : E) (f₀ : F) (he : q f₀ = h (p e))
    (hf : (map ((⟨h, h.continuous⟩ : C(X, Y)).comp p) e).range ≤
      (mapOfEq q he).range)
    (hg : (map ((⟨h.symm, h.symm.continuous⟩ : C(Y, X)).comp q) f₀).range ≤
      (mapOfEq p (show p e = h.symm (q f₀) by rw [he, h.symm_apply_apply])).range) :
    ∃ L : E ≃ₜ F, L e = f₀ ∧
      (∀ z, q (L z) = h (p z)) ∧ (∀ z, p (L.symm z) = h.symm (q z)) := by
  obtain ⟨f, ⟨hfe, hfq⟩, _⟩ := hq.existsUnique_continuousMap_lifts_of_range_le he hf
  obtain ⟨g, ⟨hgf, hgp⟩, _⟩ := hp.existsUnique_continuousMap_lifts_of_range_le
    (f := (⟨h.symm, h.symm.continuous⟩ : C(Y, X)).comp q)
    (show p e = h.symm (q f₀) by rw [he, h.symm_apply_apply]) hg
  have hf' : ∀ z, q (f z) = h (p z) := congrFun hfq
  have hg' : ∀ z, p (g z) = h.symm (q z) := congrFun hgp
  exact ⟨coveringConjugacy hp hq h f g hf' hg' e f₀ hfe hgf, hfe, hf', hg'⟩

#print axioms covering_conjugacy_of_range_le
end HodgeLean.Foundations.Library.Hurwitz
