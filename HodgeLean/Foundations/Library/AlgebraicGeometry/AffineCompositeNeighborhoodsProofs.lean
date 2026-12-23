module

public import Mathlib.AlgebraicGeometry.AffineScheme

/-! Common affine neighborhoods of a composable pair. -/

public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- Shrink two triples of open neighborhoods to one composable affine triple.
Source: Mathlib v4.36.0, AffineScheme.lean, `exists_isAffineOpen_mem_and_subset`
(checked against source, applied successively). -/
theorem exists_common_affine_composite_neighborhoods_aux
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {x : X}
    {U₁ U₂ : X.Opens} {V₁ V₂ : Y.Opens} {W₁ W₂ : Z.Opens}
    (hx : x ∈ U₁ ⊓ U₂) (hy : f x ∈ V₁ ⊓ V₂) (hz : g (f x) ∈ W₁ ⊓ W₂) :
    ∃ (U : X.Opens) (V : Y.Opens) (W : Z.Opens),
      IsAffineOpen U ∧ IsAffineOpen V ∧ IsAffineOpen W ∧
      x ∈ U ∧ f x ∈ V ∧ g (f x) ∈ W ∧
      U ≤ U₁ ⊓ U₂ ∧ V ≤ V₁ ⊓ V₂ ∧ W ≤ W₁ ⊓ W₂ ∧
      U ≤ f ⁻¹ᵁ V ∧ V ≤ g ⁻¹ᵁ W := by
  obtain ⟨W, hW, hzW, hWsub⟩ := exists_isAffineOpen_mem_and_subset hz
  have hy' : f x ∈ (V₁ ⊓ V₂) ⊓ g ⁻¹ᵁ W := ⟨hy, hzW⟩
  obtain ⟨V, hV, hyV, hVsub⟩ := exists_isAffineOpen_mem_and_subset hy'
  have hx' : x ∈ (U₁ ⊓ U₂) ⊓ f ⁻¹ᵁ V := ⟨hx, hyV⟩
  obtain ⟨U, hU, hxU, hUsub⟩ := exists_isAffineOpen_mem_and_subset hx'
  exact ⟨U, V, W, hU, hV, hW, hxU, hyV, hzW,
    fun _ h => (hUsub h).1, fun _ h => (hVsub h).1, hWsub,
    fun _ h => (hUsub h).2, fun _ h => (hVsub h).2⟩

#print axioms exists_common_affine_composite_neighborhoods_aux

end AlgebraicGeometry
