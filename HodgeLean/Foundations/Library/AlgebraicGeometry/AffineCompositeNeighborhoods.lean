module

public import HodgeLean.Foundations.Library.AlgebraicGeometry.AffineCompositeNeighborhoodsProofs

/-! Affine neighborhoods for a composable pair of scheme maps.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- Shrink two triples of open neighborhoods to one composable affine triple.
Source: Mathlib v4.36.0, AffineScheme.lean, `exists_isAffineOpen_mem_and_subset`
(checked against source, applied successively). -/
theorem exists_common_affine_composite_neighborhoods
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {x : X}
    {U₁ U₂ : X.Opens} {V₁ V₂ : Y.Opens} {W₁ W₂ : Z.Opens}
    (hx : x ∈ U₁ ⊓ U₂) (hy : f x ∈ V₁ ⊓ V₂) (hz : g (f x) ∈ W₁ ⊓ W₂) :
    ∃ (U : X.Opens) (V : Y.Opens) (W : Z.Opens),
      IsAffineOpen U ∧ IsAffineOpen V ∧ IsAffineOpen W ∧
      x ∈ U ∧ f x ∈ V ∧ g (f x) ∈ W ∧
      U ≤ U₁ ⊓ U₂ ∧ V ≤ V₁ ⊓ V₂ ∧ W ≤ W₁ ⊓ W₂ ∧
      U ≤ f ⁻¹ᵁ V ∧ V ≤ g ⁻¹ᵁ W :=
  exists_common_affine_composite_neighborhoods_aux f g hx hy hz

#print axioms exists_common_affine_composite_neighborhoods

end AlgebraicGeometry
