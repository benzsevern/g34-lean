module

public import HodgeLean.Foundations.Program.G34Native.SaturatedProjectorHodge
public import HodgeLean.Foundations.Program.PrymFamilyCentre
public import HodgeLean.Foundations.Program.G34Native.ThetaFactorPolarization
public import HodgeLean.Papers.WeilIsogenyInterfaces

@[expose] public section

/-! # The polarized model of a saturated rational projector

The model, integral marking, quadratic action and degree-two class all use the same
saturated lattice. No dimension or Hodge number is an input to this construction.
-/

set_option maxHeartbeats 400000
set_option maxRecDepth 2000
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Papers
open HodgeLean.Foundations HodgeLean.Foundations.Symplectic
open scoped TensorProduct CategoryTheory.MonObj
namespace HodgeLean.Foundations.Program.G34Native

variable {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
variable (a : Λ →+ Λ) (N : ℕ) (ha : ∀ x, a (a x) = N • a x) (hN : N ≠ 0)
variable (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
  (haF : F ≤ F.comap (b2_cplxMap a))
  (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q)

local instance eigenLatticeFinite : Module.Finite ℤ (projectorLattice a N) :=
  Module.Finite.of_injective (projectorLattice a N).subtype Subtype.val_injective
local instance eigenLatticeFree : Module.Free ℤ (projectorLattice a N) :=
  Module.Free.of_basis (Submodule.basisOfPid (Module.Free.chooseBasis ℤ Λ)
    (projectorLattice a N)).2

/-- The period filtration pulled back along the saturated integral inclusion.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §§5.3, 12.1. -/
def projectorF : Submodule ℂ (ℂ ⊗[ℤ] projectorLattice a N) :=
  F.comap (b2_cplxMap (projectorLattice a N).subtype.toAddMonoidHom)

variable (φ : projectorLattice a N →+ projectorLattice a N)
  (hsq : ∀ x, φ (φ x) = (-3 : ℤ) • x)
  (hφ : projectorF a N F ≤ (projectorF a N F).comap (b2_cplxMap φ))

/-- The polarized projective model with the retained quadratic action on the saturated image.
Source: Birkenhake–Lange, Theorem 4.5.1, §§5.3, 12.1; `b63g2_sixfold`. -/
def saturatedFactor : g32t_Sixfold :=
  b63g2_sixfold (projectorLattice a N) (projectorF a N F)
    (projectorWeightOne a N ha hN F hF haF) (projectorQ a N Q)
    (projectorRiemann a N F Q hQ) φ hsq hφ

/-- The integral marking of the very same saturated lattice on the factor.
Source: Birkenhake–Lange, §§1.1–1.2; `b5_periodEquiv`. -/
def saturatedFactorMark : projectorLattice a N ≃+
    b2_abelianLattice (saturatedFactor a N ha hN F hF haF Q hQ φ hsq hφ).X :=
  b5_periodEquiv _ _ (projectorWeightOne a N ha hN F hF haF) _
    (projectorRiemann a N F Q hQ)

/-- Rational characters transported along the integral marking, with no independent choice.
Source: Birkenhake–Lange, §§1.1–1.2. -/
def markedCharacters {L M : Type} [AddCommGroup L] [AddCommGroup M] (e : L ≃+ M) :
    (M →+ ℚ) ≃ₗ[ℚ] (L →+ ℚ) where
  toFun χ := χ.comp e.toAddMonoidHom
  invFun χ := χ.comp e.symm.toAddMonoidHom
  left_inv χ := by ext x; exact congrArg χ (e.apply_symm_apply x)
  right_inv χ := by ext x; exact congrArg χ (e.symm_apply_apply x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- H¹ of the constructed factor identified with rational characters of its saturated
subspace of the original curve's integral periods.
Source: Birkenhake–Lange, §§1.1–1.2, 12.1; `abelianPeriodEquiv`. -/
def saturatedFactorH1 :
    HQ (saturatedFactor a N ha hN F hF haF Q hQ φ hsq hφ).X 1 ≃ₗ[ℚ]
      (projectorLattice a N →+ ℚ) :=
  (abelianPeriodEquiv _).trans
    (markedCharacters (saturatedFactorMark a N ha hN F hF haF Q hQ φ hsq hφ))

/-- The H¹ marking evaluates on the specified integral periods.
Source: the definitions `saturatedFactorH1` and `saturatedFactorMark`. -/
theorem saturatedFactorH1_apply
    (u : HQ (saturatedFactor a N ha hN F hF haF Q hQ φ hsq hφ).X 1)
    (x : projectorLattice a N) :
    saturatedFactorH1 a N ha hN F hF haF Q hQ φ hsq hφ u x =
      abelianPeriodEquiv _ u (saturatedFactorMark a N ha hN F hF haF Q hQ φ hsq hφ x) := rfl

/-- The factor dimension is half the rank of the saturated lattice.
Source: Birkenhake–Lange, §1.1; `b63g_model_finrank`. -/
theorem saturatedFactor_rank :
    Module.finrank ℤ (projectorLattice a N) =
      2 * TopologicalSpace.dim (saturatedFactor a N ha hN F hF haF Q hQ φ hsq hφ).X.left :=
  b63g_model_finrank _ _ (projectorWeightOne a N ha hN F hF haF)
    _ (projectorRiemann a N F Q hQ)

/-- The restricted polarization is nondegenerate on the constructed model.
Source: Birkenhake–Lange, §§4.1–4.2, 5.3; `b2_abelian_nondegenerate`. -/
theorem saturatedFactor_nondegenerate :
    IsNondegenerate (polarizationVec
      (torusCohomology_cupProductOf (saturatedFactor a N ha hN F hF haF Q hQ φ hsq hφ).X)
      (saturatedFactor a N ha hN F hF haF Q hQ φ hsq hφ).pol) :=
  thetaFactor_nondegenerate _ _ (projectorWeightOne a N ha hN F hF haF) _
    (projectorRiemann a N F Q hQ) φ hsq hφ

/-- The action is Rosati-skew for the original restricted form.
Source: Birkenhake–Lange, §§5.1, 12.1; `b63g2_sixfold_rosati`. -/
theorem saturatedFactor_rosati
    (hskew : ∀ x y, projectorQ a N Q (φ x) y = -projectorQ a N Q x (φ y)) :
    let X := saturatedFactor a N ha hN F hF haF Q hQ φ hsq hφ
    letI := (torusCohomology_cupProductOf X.X).finite
    IsRosatiSkew (polarizationVec (torusCohomology_cupProductOf X.X) X.pol) X.W.J :=
  b63g2_sixfold_rosati _ _ (projectorWeightOne a N ha hN F hF haF) _
    (projectorRiemann a N F Q hQ) φ hsq hφ hskew

/-- Positivity of the class of the restricted integral form on the constructed model.
Source: Birkenhake–Lange, §§4.1–4.2, 5.3; `b63g4_abelian_positive`. -/
theorem saturatedFactor_positive :
    let X := saturatedFactor a N ha hN F hF haF Q hQ φ hsq hφ
    ∀ h : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf X.X) X.pol),
      PolarizationPositive (finiteBetti_abelian X.X) (spec_bettiDeRhamIso_abelian X.X)
        (hodgeDecomposition_of_abelian X.X) (torusCohomology_cupProductOf X.X) h :=
  thetaFactor_positive _ _ (projectorWeightOne a N ha hN F hF haF) _
    (projectorRiemann a N F Q hQ) φ hsq hφ

/-- The integral Chern pairing on marked periods is the original curve pairing restricted to
the saturated lattice, with its sign and scale retained.
Source: Birkenhake–Lange, §2.2, Theorem 4.5.1; `b5_polarization_normalized`. -/
theorem saturatedFactor_pairing (x y : projectorLattice a N) :
    b5_originalChernPairing _ _ (projectorWeightOne a N ha hN F hF haF) _
      (projectorRiemann a N F Q hQ)
      (saturatedFactorMark a N ha hN F hF haF Q hQ φ hsq hφ x)
      (saturatedFactorMark a N ha hN F hF haF Q hQ φ hsq hφ y) = Q x y :=
  b5_polarization_normalized _ _ (projectorWeightOne a N ha hN F hF haF) _
    (projectorRiemann a N F Q hQ) x y

end HodgeLean.Foundations.Program.G34Native
