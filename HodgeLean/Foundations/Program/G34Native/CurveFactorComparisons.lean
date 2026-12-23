module

public import HodgeLean.Foundations.Program.G34Native.CurveFactorData
public import HodgeLean.Foundations.Program.G34Native.SaturatedFactorComparisons
public import HodgeLean.Papers.PrymFamilyInterfaces

@[expose] public section

/-! # The geometric comparisons of a retained curve factor -/

set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Papers HodgeLean.Foundations
open HodgeLean.Foundations.Symplectic
open scoped TensorProduct Manifold ContDiff CategoryTheory.MonObj
namespace HodgeLean.Foundations.Program.G34Native
variable {G : Type} [Group G] [Fintype G] {r : ℕ}
variable (D : GaloisCurveCover G r) (B : CurveFactorData D)
local instance comparisonCurveFinite : Module.Finite ℤ (b3_periodLattice ℂ D.C) :=
  b3_periodLattice_finite (by simp)
local instance comparisonCurveFree : Module.Free ℤ (b3_periodLattice ℂ D.C) :=
  b3_periodLattice_free

/-- The abelian factor maps into the Jacobian of the original cover.
Source: Birkenhake–Lange, §§5.3, 12.1; `saturatedFactorToAmbient`. -/
def CurveFactorData.toJacobian : ComplexPoint (B.fiber D).X → b3_Jacobian ℂ D.C :=
  saturatedFactorToAmbient (b4_groupEnd ℂ B.coefficient) B.denominator B.projector_sq
    B.denominator_ne_zero (b3_periodF ℂ D.C) (b3_isWeightOne (by simp))
    (b4_groupEnd_periodF D.holomorphic_action B.coefficient) B.intersection
    (b3_intersectionForm_isRiemannForm (by simp) B.intersection B.intersection_spec)
    (B.operator D) (B.operator_sq D) (B.operator_preserves D)

/-- The comparison identifies the factor with a subtorus of that same Jacobian.
Source: Birkenhake–Lange, §§5.3, 12.1; `saturatedFactorToAmbient_injective`. -/
theorem CurveFactorData.toJacobian_injective : Function.Injective (B.toJacobian D) :=
  saturatedFactorToAmbient_injective (b4_groupEnd ℂ B.coefficient) B.denominator B.projector_sq
    B.denominator_ne_zero (b3_periodF ℂ D.C) (b3_isWeightOne (by simp))
    (b4_groupEnd_periodF D.holomorphic_action B.coefficient) B.intersection
    (b3_intersectionForm_isRiemannForm (by simp) B.intersection B.intersection_spec)
    (B.operator D) (B.operator_sq D) (B.operator_preserves D)

/-- The comparison image is the specified group-ring image on the original Jacobian.
Source: Birkenhake–Lange, §§5.3, 12.1; `saturatedFactorToAmbient_range`. -/
theorem CurveFactorData.toJacobian_range : Set.range (B.toJacobian D) =
    ((b2_torusHom (b3_periodF ℂ D.C) (b3_periodF ℂ D.C)
      (b4_groupEnd ℂ B.coefficient)
      (b4_groupEnd_periodF D.holomorphic_action B.coefficient)).range : Set (b3_Jacobian ℂ D.C)) :=
  saturatedFactorToAmbient_range (b4_groupEnd ℂ B.coefficient) B.denominator B.projector_sq
    B.denominator_ne_zero (b3_periodF ℂ D.C) (b3_isWeightOne (by simp))
    (b4_groupEnd_periodF D.holomorphic_action B.coefficient) B.intersection
    (b3_intersectionForm_isRiemannForm (by simp) B.intersection B.intersection_spec)
    (B.operator D) (B.operator_sq D) (B.operator_preserves D)

/-- The factor's dimension is half the rank of the saturated cover-period image.
Source: Birkenhake–Lange, §1.1; `saturatedFactor_rank`. -/
theorem CurveFactorData.rank : Module.finrank ℤ (B.lattice D) =
    2 * TopologicalSpace.dim (B.fiber D).X.left :=
  saturatedFactor_rank (b4_groupEnd ℂ B.coefficient) B.denominator B.projector_sq
    B.denominator_ne_zero (b3_periodF ℂ D.C) (b3_isWeightOne (by simp))
    (b4_groupEnd_periodF D.holomorphic_action B.coefficient) B.intersection
    (b3_intersectionForm_isRiemannForm (by simp) B.intersection B.intersection_spec)
    (B.operator D) (B.operator_sq D) (B.operator_preserves D)

/-- The first Hodge count comes from the negative eigenpiece of the original filtration.
Source: Birkenhake–Lange, Theorem 1.4.1, §5.5; `saturatedFactor_h10`. -/
theorem CurveFactorData.h10 : g32h_h10 (B.fiber D) =
    Module.finrank ℂ ↥(B.filtration D ⊓ Module.End.eigenspace (b2_cplxMap (B.operator D))
      (-HodgeBlocks.WeilAction.omegaC 3)) :=
  saturatedFactor_h10 (b4_groupEnd ℂ B.coefficient) B.denominator B.projector_sq
    B.denominator_ne_zero (b3_periodF ℂ D.C) (b3_isWeightOne (by simp))
    (b4_groupEnd_periodF D.holomorphic_action B.coefficient) B.intersection
    (b3_intersectionForm_isRiemannForm (by simp) B.intersection B.intersection_spec)
    (B.operator D) (B.operator_sq D) (B.operator_preserves D)

/-- The second Hodge count comes from the positive eigenpiece of the original filtration.
Source: Birkenhake–Lange, Theorem 1.4.1, §5.5; `saturatedFactor_h01`. -/
theorem CurveFactorData.h01 : g32h_h01 (B.fiber D) =
    Module.finrank ℂ ↥(B.filtration D ⊓ Module.End.eigenspace (b2_cplxMap (B.operator D))
      (HodgeBlocks.WeilAction.omegaC 3)) :=
  saturatedFactor_h01 (b4_groupEnd ℂ B.coefficient) B.denominator B.projector_sq
    B.denominator_ne_zero (b3_periodF ℂ D.C) (b3_isWeightOne (by simp))
    (b4_groupEnd_periodF D.holomorphic_action B.coefficient) B.intersection
    (b3_intersectionForm_isRiemannForm (by simp) B.intersection B.intersection_spec)
    (B.operator D) (B.operator_sq D) (B.operator_preserves D)

/-- The restricted polarization is nondegenerate on this cover's factor.
Source: Birkenhake–Lange, §§4.1–4.2, 5.3; `saturatedFactor_nondegenerate`. -/
theorem CurveFactorData.nondegenerate : IsNondegenerate
    (polarizationVec (torusCohomology_cupProductOf (B.fiber D).X) (B.fiber D).pol) :=
  saturatedFactor_nondegenerate (b4_groupEnd ℂ B.coefficient) B.denominator B.projector_sq
    B.denominator_ne_zero (b3_periodF ℂ D.C) (b3_isWeightOne (by simp))
    (b4_groupEnd_periodF D.holomorphic_action B.coefficient) B.intersection
    (b3_intersectionForm_isRiemannForm (by simp) B.intersection B.intersection_spec)
    (B.operator D) (B.operator_sq D) (B.operator_preserves D)

/-- The quadratic group-ring action is Rosati-skew for the restricted polarization.
Source: Birkenhake–Lange, §§5.1, 12.1; `saturatedFactor_rosati`. -/
theorem CurveFactorData.rosati :
    letI := (torusCohomology_cupProductOf (B.fiber D).X).finite
    IsRosatiSkew (polarizationVec (torusCohomology_cupProductOf (B.fiber D).X)
      (B.fiber D).pol) (B.fiber D).W.J :=
  saturatedFactor_rosati (b4_groupEnd ℂ B.coefficient) B.denominator B.projector_sq
    B.denominator_ne_zero (b3_periodF ℂ D.C) (b3_isWeightOne (by simp))
    (b4_groupEnd_periodF D.holomorphic_action B.coefficient) B.intersection
    (b3_intersectionForm_isRiemannForm (by simp) B.intersection B.intersection_spec)
    (B.operator D) (B.operator_sq D) (B.operator_preserves D) (fun x y ↦ B.quadratic_skew x y)

/-- Positivity uses the restricted intersection form with its original sign and scale.
Source: Birkenhake–Lange, §§4.1–4.2, 5.3; `saturatedFactor_positive`. -/
theorem CurveFactorData.positive :
    ∀ h : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf (B.fiber D).X)
        (B.fiber D).pol),
      PolarizationPositive (finiteBetti_abelian (B.fiber D).X)
        (spec_bettiDeRhamIso_abelian (B.fiber D).X)
        (hodgeDecomposition_of_abelian (B.fiber D).X)
        (torusCohomology_cupProductOf (B.fiber D).X) h :=
  saturatedFactor_positive (b4_groupEnd ℂ B.coefficient) B.denominator B.projector_sq
    B.denominator_ne_zero (b3_periodF ℂ D.C) (b3_isWeightOne (by simp))
    (b4_groupEnd_periodF D.holomorphic_action B.coefficient) B.intersection
    (b3_intersectionForm_isRiemannForm (by simp) B.intersection B.intersection_spec)
    (B.operator D) (B.operator_sq D) (B.operator_preserves D)

end HodgeLean.Foundations.Program.G34Native
