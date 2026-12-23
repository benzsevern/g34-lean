module

public import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceComparison
public import HodgeLean.Foundations.Program.SchoenPolynomialProjectivePermutations
public import Mathlib.Basic.Complex.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HodgeLean.Foundations.Program

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic.G34RetainedCubicMarkedComparisonProofs

private theorem integralCoordinates_eq (N : ℕ) :
    s2_polynomialIntegralCoordinates ℂ (Fin (N + 1)) =
      @ProjSpace.mvMapGraded (ULift.{0} ℤ) _ ℂ _ (ProjSpace.integerCoefficientAlgebra ℂ) N := by
  have hmap : (s2_polynomialIntegralCoordinates ℂ (Fin (N + 1))).toRingHom =
      MvPolynomial.map (@algebraMap (ULift ℤ) ℂ _ _ (ProjSpace.integerCoefficientAlgebra ℂ)) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      rw [MvPolynomial.map_C]
      change (MvPolynomial.eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom)
        MvPolynomial.X) (C z) = C (z.down : ℂ)
      rw [eval₂Hom_C]
      exact (map_intCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin (N + 1)) ℂ) z.down).symm
    · intro i
      exact (s2_polynomialIntegralCoordinates_X _ _ i).trans (MvPolynomial.map_X _ i).symm
  exact GradedRingHom.ext fun f ↦ DFunLike.congr_fun hmap f

private theorem comparison_eq (N : ℕ) :
    (s2_polynomialProjectiveSpaceIso ℂ (Fin (N + 1))).hom =
      (ProjSpace.projectiveSpaceIso ℂ N).inv := by
  change _ = ProjSpace.projectiveSpaceComparison ℂ N
  apply pullback.hom_ext
  · change _ ≫ ProjectiveSpace.toBase _ _ = _ ≫ ProjectiveSpace.toBase _ _
    rw [s2_polynomialProjectiveSpaceIso_toBase, ProjSpace.projectiveSpaceComparison_toBase]
    rfl
  · calc
      _ = Proj.map (s2_polynomialIntegralCoordinates ℂ (Fin (N + 1)))
          (s2_polynomialIntegralCoordinates_irrelevant ℂ (Fin (N + 1))) :=
        s2_polynomialProjectiveSpaceIso_snd ℂ (Fin (N + 1))
      _ = @ProjSpace.map (ULift.{0} ℤ) _ ℂ _ (ProjSpace.integerCoefficientAlgebra ℂ) N := by
        rw [ProjSpace.map_eq]
        congr 1
        exact integralCoordinates_eq N
      _ = _ := (ProjSpace.projectiveSpaceComparison_snd ℂ N).symm

theorem retainedCubic_projectiveComparisons_comp_aux (N : ℕ) :
    (ProjSpace.projectiveSpaceIso ℂ N).hom ≫
      (s2_polynomialProjectiveSpaceIso ℂ (Fin (N + 1))).hom = 𝟙 _ := by
  rw [comparison_eq, Iso.hom_inv_id]

#print axioms retainedCubic_projectiveComparisons_comp_aux

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic.G34RetainedCubicMarkedComparisonProofs
