module

public import HodgeLean.Foundations.Program.G34Native.SaturatedFactorModel
public import HodgeLean.Foundations.Program.G34Native.FactorIntersectionColumns

@[expose] public section

/-! # The inverse polarization on the marked pairing rows -/
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Papers HodgeLean.Foundations
open HodgeLean.Foundations.Symplectic
open scoped TensorProduct CategoryTheory.MonObj
namespace HodgeLean.Foundations.Program.G34Native

/-- The inverse polarization of the theta model evaluates on its original marked
pairing rows as the original integral form, with coefficient one.
Source: Birkenhake–Lange, Complex Abelian Varieties, §§4.1–4.2, 5.3. -/
theorem thetaModel_pairing_rows
    (L : Type) [AddCommGroup L] [Module.Finite ℤ L] [Module.Free ℤ L]
    (F : Submodule ℂ (ℂ ⊗[ℤ] L)) (hF : b2_IsWeightOne L F)
    (Q : LinearMap.BilinForm ℤ L) (hQ : b2_IsRiemannForm L F Q)
    (x y : L) :
    letI := b5_groupObj L F hF Q hQ
    letI : IsIntegral (b5_model L F hF Q).left := b5_integral L F hF Q hQ
    letI := b5_smooth L F hF Q hQ
    letI := b5_projective L F hF Q hQ
    let X := b5_model L F hF Q
    let e := b5_periodEquiv L F hF Q hQ
    let P := (abelianPeriodEquiv X).trans (markedCharacters e)
    let row := fun z : L => (Int.castAddHom ℚ).comp (Q z).toAddMonoidHom
    polarizationForm (torusCohomology_cupProductOf X)
      (b2_abelian_nondegenerate X (b63g_modelForm L F hF Q hQ)
        (b63g_modelForm_riemann L F hF Q hQ))
      (P.symm (row x)) (P.symm (row y)) = (Q x y : ℚ) := by
  letI := b5_groupObj L F hF Q hQ
  letI : IsIntegral (b5_model L F hF Q).left := b5_integral L F hF Q hQ
  letI := b5_smooth L F hF Q hQ
  letI := b5_projective L F hF Q hQ
  let X := b5_model L F hF Q
  let e := b5_periodEquiv L F hF Q hQ
  let P := (abelianPeriodEquiv X).trans (markedCharacters e)
  let row := fun z : L => (Int.castAddHom ℚ).comp (Q z).toAddMonoidHom
  have hc (z : L) : P.symm (row z) = b63g4_column X (b63g_modelForm L F hF Q hQ) (e z) := by
    apply P.injective
    rw [P.apply_symm_apply]
    ext w
    change (Q z w : ℚ) = abelianPeriodEquiv X
      (b63g4_column X (b63g_modelForm L F hF Q hQ) (e z)) (e w)
    simp only [b63g4_column, AddMonoidHom.mk'_apply, LinearEquiv.apply_symm_apply,
      AddMonoidHom.comp_apply]
    change (Q z w : ℚ) = (Q (e.symm (e z)) (e.symm (e w)) : ℚ)
    rw [e.symm_apply_apply, e.symm_apply_apply]
  change polarizationForm _ _ (P.symm (row x)) (P.symm (row y)) = _
  rw [hc, hc, b63g4_polarizationForm_column X (b63g_modelForm L F hF Q hQ)
    (b63g_modelForm_riemann L F hF Q hQ) (e x) (e y)]
  change (Q (e.symm (e x)) (e.symm (e y)) : ℚ) = (Q x y : ℚ)
  rw [e.symm_apply_apply, e.symm_apply_apply]

end HodgeLean.Foundations.Program.G34Native
