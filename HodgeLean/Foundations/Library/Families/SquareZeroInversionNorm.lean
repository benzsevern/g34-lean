module

public import HodgeLean.Foundations.Library.Families.SquareZeroInversionNormProofs

/-! # Inversion norm on a square-zero thickening

The inversion sign and affine degree zero give a Čech coboundary for the norm
transition. Square-zero line comparison gives a trivialization of the norm of an
invertible module with trivial reduction.
-/

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj MonoidalCategory
open HodgeLean.Foundations.Program (RelativeAbelianScheme)

universe u

namespace HodgeLean.Foundations.Library.Families.SquareZeroInversionNorm

open StructureCechProduct (refinedPullbackOneCochain)
open WeilModuliSmallLiftRosatiRigid (IsIdealCoboundary IsIdealCocycle OneCochain)

/-- On a common affine refinement, an ideal cocycle and its inversion pullback
sum to an ideal coboundary. The additive statement applies to any base closed immersion.
Source: `foundation-weil-symsquare.md` at `61febd5917`, §2, item 3, using the Čech
differential of Stacks Project (2026), Eq. 20.9.0.1 (Tag 01ED). -/
public theorem norm_transition_isIdealCoboundary
    {S S₀ X₀ : Scheme.{u}} [IsAffine S] (A : RelativeAbelianScheme S)
    {σ : S₀ ⟶ S} [IsClosedImmersion σ] {r : X₀ ⟶ A.total.left} {p₀ : X₀ ⟶ S₀}
    (h : IsPullback r p₀ A.total.hom σ) (K L : A.total.left.OrderedAffineCover)
    (original inverted : L.ι → K.ι)
    (horiginal : ∀ a, L.U a ≤ (𝟙 A.total.left) ⁻¹ᵁ K.U (original a))
    (hinverted : ∀ a, L.U a ≤ ι[A.total].left ⁻¹ᵁ K.U (inverted a))
    (z : OneCochain K.U) (hz : IsIdealCocycle r K.U z) :
    IsIdealCoboundary r L.U
      (refinedPullbackOneCochain (𝟙 A.total.left) K L original horiginal z +
        refinedPullbackOneCochain ι[A.total].left K L inverted hinverted z) :=
  norm_transition_isIdealCoboundary_aux A h K L original inverted horiginal hinverted z hz

/-- On an abelian scheme over an affine base, an invertible module with trivial
restriction along a base square-zero closed immersion has trivial inversion norm.
Source: `foundation-weil-symsquare.md` at `61febd5917`, §2, items 2–3, using the
square-zero units sequence of Stacks Project (2026), Lemma 37.4.1 (Tag 0C6R). -/
public theorem nonempty_tensor_inv_pullback_iso_unit_of_trivial_reduction
    {S S₀ X₀ : Scheme.{u}} [IsAffine S] (A : RelativeAbelianScheme S)
    {σ : S₀ ⟶ S} [IsClosedImmersion σ] (hsq : σ.ker ^ 2 = ⊥)
    {r : X₀ ⟶ A.total.left} {p₀ : X₀ ⟶ S₀} (h : IsPullback r p₀ A.total.hom σ)
    (P : A.total.left.Modules) (hP : Scheme.Modules.IsInvertible P)
    (h₀ : Nonempty ((Scheme.Modules.pullback r).obj P ≅ 𝟙_ X₀.Modules)) :
    Nonempty (P ⊗ (Scheme.Modules.pullback ι[A.total].left).obj P ≅ 𝟙_ A.total.left.Modules) :=
  nonempty_tensor_inv_pullback_iso_unit_of_trivial_reduction_aux A hsq h P hP h₀

#print axioms norm_transition_isIdealCoboundary
#print axioms nonempty_tensor_inv_pullback_iso_unit_of_trivial_reduction

end HodgeLean.Foundations.Library.Families.SquareZeroInversionNorm
