module

public import HodgeLean.Foundations.Library.Families.FlatLineUnitaryCoordinatesProofs

/-! # Integral Chern class and unitary flat coordinates

Implication from cocycle coordinates for an actual analytified line to its Chern periods,
and from integral Chern vanishing to unitary constant-factor coordinates. The comparison
with the inversion action at half-periods is deferred. -/

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory TopologicalSpace
open HodgeLean.Adapters HodgeLean.Foundations.Program
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.LefschetzOneOne.StageTwo
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.FlatLineCoordinates

/-- The alternating logarithm of a factor of the actual analytified line is the negative of
the corresponding period evaluation of its Chern class. `rationalChernClass` applies the
coefficient map from integral to rational cohomology before `bh4_periodPair`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Theorem 2.1.2
and Corollary 1.3.2 (checked against source). -/
theorem logAlternation_eq_neg_integralChernPeriod
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (L : Line X.left) (u : MarkedUniformization X)
    (c : b5_V (Fin u.rank → ℤ) u.filtration ≃L[ℂ] (Fin (dim X.left) → ℂ))
    (a : Fin (dim X.left) → ℂ)
    (hcover : ∀ z, u.cover z = (complexExponential X (dim X.left) (c z + a)).toMul)
    (hperiod : ∀ l, c (b5_lattice (Fin u.rank → ℤ) u.filtration l) ∈ abelianPeriodLattice X)
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (he : ∀ l, Differentiable ℂ (e l)) (coords : HasCocycleCoordinates X L.module u e)
    (f : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ)
    (hlog : ∀ l z, e l z = Complex.exp (2 * Real.pi * Complex.I * f l z))
    (hf : ∀ l, Continuous (f l)) (l m : Fin u.rank → ℤ) :
    f m (b5_lattice (Fin u.rank → ℤ) u.filtration l) + f l 0 -
      f l (b5_lattice (Fin u.rank → ℤ) u.filtration m) - f m 0 =
    -(bh4_periodPair X
      ⟨c (b5_lattice (Fin u.rank → ℤ) u.filtration l), hperiod l⟩
      ⟨c (b5_lattice (Fin u.rank → ℤ) u.filtration m), hperiod m⟩
      (rationalChernClass X
        (framePicardMap X (analyticLineClass X (AnalyticPullback.analytifiedLine X L)))) : ℂ) :=
  logAlternation_eq_neg_integralChernPeriod_aux X L u c a hcover hperiod he coords f hlog hf l m

#print axioms logAlternation_eq_neg_integralChernPeriod

/-- Integral Chern vanishing gives unitary constant-factor coordinates for the actual analytified
line in the chosen marking.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Theorem 2.2.3
(checked against source). -/
theorem exists_unitaryFlatCocycleCoordinates_of_integralChernClass_eq_zero
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (L : Line X.left) (u : MarkedUniformization X)
    (hchern : integralChernClass X
      (framePicardMap X (analyticLineClass X (AnalyticPullback.analytifiedLine X L))) = 0) :
    ∃ χ : AddChar (Fin u.rank → ℤ) ℂ,
      (∀ l, ‖χ l‖ = 1) ∧ Nonempty (HasCocycleCoordinates X L.module u (fun l _ ↦ χ l)) :=
  exists_unitaryFlatCocycleCoordinates_of_integralChernClass_eq_zero_aux X L u hchern

#print axioms exists_unitaryFlatCocycleCoordinates_of_integralChernClass_eq_zero

end HodgeLean.Foundations.Library.Families.FlatLineCoordinates
