module

public import HodgeLean.Foundations.Library.Families.ThetaAmpleSections
public import HodgeLean.Foundations.Library.Families.ThetaFactorLineComparison
public import HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeThetaReferenceSections
public import HodgeLean.Foundations.Library.Analytic.GAGALineIsomorphism
public import HodgeLean.Foundations.Library.Hilbert.HilbertCohomologyInputsProofs

/-! # The analytic and algebraic comparisons with the reference hyperplane line -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Analytic
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeCubeThetaComparison
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeThetaReferenceSections
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

/-- The reference analytic coordinates for a presented line identify its actual coordinate
sections with the chosen theta basis.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §4.1 and Cor. 4.5.3
(checked against source). -/
structure ReferenceFactorCoordinates (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (u : MarkedUniformization X)
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (a : b5_V (Fin u.rank → ℤ) u.filtration)
    {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℂ
      (b5_sections (Fin u.rank → ℤ) u.filtration u.weightOne Q 3))
    {M : X.left.Modules} (P : M.ProjPresentation X.hom n) where
  coordinates : HasFactorCoordinates X M u Q 3 a
  basis_value : ∀ i (z : b5_V (Fin u.rank → ℤ) u.filtration),
    (coordinates.sections ⊤ (analytifyGlobalSection X M (P.σ i))).val ⟨z, trivial⟩ = (b i).val z

/-- The analytic cube factor and the corresponding projective hyperplane determine an
isomorphism of the actual algebraic lines. Its analytification is the comparison
that identifies their coordinates under the same translated cover.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §4.1 and
Cor. 4.5.3, and Serre, *Géométrie algébrique et géométrie analytique* (1956), §3,
no. 12, Thm. 2 (checked against source). -/
def cubeIso_of_translatedFactor
    (hGAGA : GAGALineGlobalSectionSurjectivity)
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (u : MarkedUniformization X) (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q)
    (a : b5_V (Fin u.rank → ℤ) u.filtration)
    (L : X.left.Modules) (hL : L.IsInvertible)
    (h : HasFactorCoordinates X (L.tensorPow 3) u Q 3 a)
    (e : X ≅ b5_model (Fin u.rank → ℤ) u.filtration u.weightOne Q)
    {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℂ
      (b5_sections (Fin u.rank → ℤ) u.filtration u.weightOne Q 3))
    (hReference : HasFactorCoordinates X ((Scheme.Modules.pullback
      (e.hom.left ≫ thetaBasisMap (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ b)).obj
        (ProjSpace.twistingSheaf ℂ n)) u Q 3 a) :
    ((Scheme.Modules.pullback
      (e.hom.left ≫ thetaBasisMap (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ b)).obj
        (ProjSpace.twistingSheaf ℂ n)) ≅ L.tensorPow 3 := by
  let m := e.hom.left ≫ thetaBasisMap (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ b
  let M := (Scheme.Modules.pullback m).obj (ProjSpace.twistingSheaf ℂ n)
  have hM : M.IsInvertible := (ProjSpace.isInvertible_twistingSheaf ℂ n).pullback m
  have hCube := HodgeLean.Foundations.Library.Hilbert.HilbertCohomologyInputsProofs.isInvertible_tensorPow hL 3
  exact (exists_algebraicLineIso_of_analyticIso hGAGA X (lineOfInvertible hM)
    (lineOfInvertible hCube) (analyticLineIso_of_factorCoordinates hReference h)).choose

/-- The chosen algebraic isomorphism analytifies to the specified factor-coordinate comparison.
Source: Serre, *Géométrie algébrique et géométrie analytique* (1956), §3, no. 12, Thm. 2
(checked against source). -/
theorem analytify_cubeIso_of_translatedFactor
    (hGAGA : GAGALineGlobalSectionSurjectivity)
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (u : MarkedUniformization X) (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q)
    (a : b5_V (Fin u.rank → ℤ) u.filtration)
    (L : X.left.Modules) (hL : L.IsInvertible)
    (h : HasFactorCoordinates X (L.tensorPow 3) u Q 3 a)
    (e : X ≅ b5_model (Fin u.rank → ℤ) u.filtration u.weightOne Q)
    {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℂ
      (b5_sections (Fin u.rank → ℤ) u.filtration u.weightOne Q 3))
    (hReference : HasFactorCoordinates X ((Scheme.Modules.pullback
      (e.hom.left ≫ thetaBasisMap (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ b)).obj
        (ProjSpace.twistingSheaf ℂ n)) u Q 3 a) :
    (analytifyModules X).mapIso (cubeIso_of_translatedFactor hGAGA X u Q hQ a L hL h e b hReference) =
      analyticLineIso_of_factorCoordinates hReference h := by
  let m := e.hom.left ≫ thetaBasisMap (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ b
  let M := (Scheme.Modules.pullback m).obj (ProjSpace.twistingSheaf ℂ n)
  have hM : M.IsInvertible := (ProjSpace.isInvertible_twistingSheaf ℂ n).pullback m
  have hCube := HodgeLean.Foundations.Library.Hilbert.HilbertCohomologyInputsProofs.isInvertible_tensorPow hL 3
  unfold cubeIso_of_translatedFactor
  exact (exists_algebraicLineIso_of_analyticIso hGAGA X (lineOfInvertible hM)
    (lineOfInvertible hCube) (analyticLineIso_of_factorCoordinates hReference h)).choose_spec

end HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.ReferenceFactorCoordinates
#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.cubeIso_of_translatedFactor
#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.analytify_cubeIso_of_translatedFactor
