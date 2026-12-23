module

public import HodgeLean.Foundations.Program.G32Native.JointProjectiveSelfRestriction
public import HodgeLean.Foundations.Program.G32Native.RetainedEuclideanNormalField

/-!
# C3 tower numerical step, part E1: the normal-field input

Step of `supplier_c3_numerical_of_normalized_residual_aux` split out: the binding domain of the B2 wrapper
`BundleThom.joint_projective_selfRestriction_eq_bundleEuler`, supplied by the B1 theorem
`TubularEuler.retained_euclidean_normal_field_aux`, with the conormal-differential binder filled in place through
`JointProjectiveNormalGerms.prop_args_transfer` as in `RetainedEuclideanNormalFieldChecks`.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G32Native
open HodgeLean.Foundations.TubularEuler HodgeLean.Foundations.BundleThom
open scoped BigOperators Manifold ContDiff

namespace HodgeLean.Foundations.Program.SchoenC3Tower

/-- The normal-field input of the projective numerical step, from the B1 theorem. Source: Schoen,
Compositio Mathematica 65 (1988), §2, Sublemma 2.7 (citation not checked against the text). -/
theorem supplier_c3_normalized_residual_normal_field :
    by_elab return (← Lean.getConstInfo
      ``HodgeLean.Foundations.BundleThom.joint_projective_selfRestriction_eq_bundleEuler).type.bindingDomain! := by
    intro Q' W' _ _ _ _ _ _ _ ι' _ k' V' v' _ j' _ hj' _ _ hD g'' n' emb hemb
    exact TubularEuler.retained_euclidean_normal_field_aux ι' k' v' j' hj'
      (TubularEuler.JointProjectiveNormalGerms.prop_args_transfer
        (fun (c : IsClosedImmersion (i1_smoothLift ι' v' j' hj').left)
            (s : SmoothOfRelativeDimension (k' + k') (Over.mk (v' ≫ W'.hom)).hom) =>
          ∀ (A : V'.Opens) (hA : IsAffineOpen A) (x : ComplexPoint Q')
            (hx : x ∈ Point.overOpen (j' ⁻¹ᵁ A)) (z : ComplexPoint (Over.mk (v' ≫ W'.hom)))
            (hz : Point.map (i1_smoothLift ι' v' j' hj') x ∈ (chartAt (Fin (k' + k') → ℂ) z).source),
            Function.Injective (retainedAffineConormalDifferential (Over.mk (v' ≫ W'.hom)) Q'
              (i1_smoothLift ι' v' j' hj') (k' + k') A hA x hx z hz) ∧
            Module.finrank ℂ (LinearMap.range (retainedAffineConormalDifferential
              (Over.mk (v' ≫ W'.hom)) Q' (i1_smoothLift ι' v' j' hj') (k' + k') A hA x hx z hz)) = k')
        _ _ _ _ hD) g'' n' emb hemb

end HodgeLean.Foundations.Program.SchoenC3Tower
