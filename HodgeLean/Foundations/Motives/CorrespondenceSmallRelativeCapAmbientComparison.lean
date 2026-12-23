module

public import HodgeLean.Foundations.Motives.CorrespondenceSmallRelativeCapHomology

@[expose] public section

/-! # Compatibility of original ambient and small-relative cap
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular AlgebraicTopology.Simplicial HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Projecting the original ambient cap agrees with capping the original
ambient class after projection to the complement-small homology model.
Source: Hatcher, Algebraic Topology, §3.3, relative cap naturality. -/
theorem smallRelativeCapHomologyMap_ambient_projection (X : TopCat.{0}) (S T : Set X) (p q : ℕ)
    (u : RelativeCochain ℚ (TopPair.ofSubset (X := X) Sᶜ) p)
    (hu : relativeCoboundary ℚ (TopPair.ofSubset (X := X) Sᶜ) p u = 0)
    (w : Homology ℚ X (p + q)) :
    let φ : AlgebraicTopology.Simplicial.Cocycle ℚ (TopCat.toSSet.obj X) p :=
      ⟨relativeCochainToAbsolute ℚ (TopPair.ofSubset (X := X) Sᶜ) p u, by
        have h := relativeCochainToAbsolute_coboundary ℚ (TopPair.ofSubset (X := X) Sᶜ) p u
        rw [hu, map_zero] at h
        exact h.symm⟩
    smallRelativeCapHomologyMap X S T p q u hu
      (HomologicalComplex.homologyMap (ccm14_smallProjection X S T) (p + q) w) =
      (relativeHomologyProjection ℚ (TopPair.ofSubset (X := X) Tᶜ) q).hom
        (capHomologyMap ℚ p q φ.1 φ.2 w) := by
  let φ : AlgebraicTopology.Simplicial.Cocycle ℚ (TopCat.toSSet.obj X) p :=
    ⟨relativeCochainToAbsolute ℚ (TopPair.ofSubset (X := X) Sᶜ) p u, by
      have h := relativeCochainToAbsolute_coboundary ℚ (TopPair.ofSubset (X := X) Sᶜ) p u
      rw [hu, map_zero] at h
      exact h.symm⟩
  let P := (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (ComplexShape.down ℕ)
    (p + q)).map (ccm14_smallProjection X S T)
  let Q := (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) q).map
    (relativeChainProjection ℚ (TopPair.ofSubset (X := X) Tᶜ))
  let C := smallRelativeCapShortComplexHom X S T p q u hu
  let D := capShortComplexHom ℚ p q φ.1 φ.2
  have hmid : (P ≫ C).τ₂ = (D ≫ Q).τ₂ := by
    have hC := smallRelativeCapShortComplexHom_middle X S T p q u hu
    have hD := capShortComplexHom_τ₂ ℚ p q φ.1 φ.2
    rw [ShortComplex.comp_τ₂, ShortComplex.comp_τ₂, hC, hD]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact smallRelativeCap_projection X S T p q u z
  have hm := AlgebraicTopology.Simplicial.homologyMap_eq_of_τ₂_eq ℚ (P ≫ C) (D ≫ Q) hmid
  rw [ShortComplex.homologyMap_comp, ShortComplex.homologyMap_comp] at hm
  exact ConcreteCategory.congr_hom hm w

#print axioms smallRelativeCapHomologyMap_ambient_projection
end HodgeLean.Foundations.Motives
