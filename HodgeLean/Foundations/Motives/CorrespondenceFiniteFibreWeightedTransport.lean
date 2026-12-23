module

public import HodgeLean.Foundations.Motives.CorrespondenceTopCycleLocalizationInjection
public import HodgeLean.Foundations.Motives.CorrespondenceFiniteFibrePushforwardSum

@[expose] public section

/-! # Canonical top-cycle transport with actual local multiplicities
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.QuotientDuality
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Local contributions over one actual finite fibre determine transport
of the original canonical top cycle with their original multiplicities.
Source: Hatcher, Algebraic Topology, Proposition 2.30 and Theorem 3.26. -/
theorem canonicalTopCycle_pushforward_of_finite_fibre_multiplicities
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (n : ℕ) [SmoothOfRelativeDimension n X.hom] [SmoothOfRelativeDimension n Y.hom]
    (hX : dim X.left = n) (hY : dim Y.left = n) (f : X ⟶ Y) (y : ComplexPoint Y)
    [Fintype ((Point.map f) ⁻¹' ({y} : Set (ComplexPoint Y)))]
    (m : (Point.map f) ⁻¹' ({y} : Set (ComplexPoint Y)) → ℚ)
    (hlocal : ∀ x : (Point.map f) ⁻¹' ({y} : Set (ComplexPoint Y)),
      relativeHomologyMap ℚ (2 * n)
        (fibreComplementPairMap (TopCat.ofHom (Point.continuousMap f)) y)
        (finiteSupportContribution (TopCat.of (ComplexPoint X))
          ((Point.map f) ⁻¹' ({y} : Set (ComplexPoint Y))) (Set.toFinite _) (2 * n) x
          (complexLocalOrientation X n x.val)) = m x • complexLocalOrientation Y n y) :
    homologyMap ℚ (2 * n) (TopCat.ofHom (Point.continuousMap f))
      (canonicalTopCycle X n hX) =
      (∑ x, m x) •
        canonicalTopCycle Y n hY := by
  letI : Fintype ((TopCat.ofHom (Point.continuousMap f)) ⁻¹'
      ({y} : Set (ComplexPoint Y))) :=
    inferInstanceAs (Fintype ((Point.map f) ⁻¹' ({y} : Set (ComplexPoint Y))))
  apply topCycle_localOrientation_injective Y n hY y
  dsimp only
  rw [finite_fibre_pushforward_local_sum]
  have hsm (c : ℚ) :
      localOrientation (TopCat.of (ComplexPoint Y)) (2 * n)
          (c • canonicalTopCycle Y n hY) y = c • complexLocalOrientation Y n y := by
    change (relativeHomologyProjection ℚ (pointComplementPair y) (2 * n)).hom
      (c • canonicalTopCycle Y n hY) = _
    rw [map_smul]
    exact congrArg (c • ·) (canonicalTopCycle_localOrientation Y n hY y)
  rw [hsm]
  simp only [canonicalTopCycle_localOrientation]
  calc
    _ = ∑ x : (Point.map f) ⁻¹' ({y} : Set (ComplexPoint Y)),
        m x • complexLocalOrientation Y n y :=
      Finset.sum_congr rfl (fun x _ => hlocal x)
    _ = _ := by
      exact Finset.sum_smul.symm

#print axioms canonicalTopCycle_pushforward_of_finite_fibre_multiplicities
end HodgeLean.Foundations.Motives
