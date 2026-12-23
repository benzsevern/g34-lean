module

public import HodgeLean.Foundations.Program.G34Native.SaturatedFactorModel
public import HodgeLean.Foundations.Program.G34Native.SaturatedCharacters
public import HodgeLean.Foundations.Program.G34Native.SaturatedTorusEmbedding
public import HodgeLean.Papers.PrymFamilyInterfaces

@[expose] public section

/-! # Comparisons retaining the saturated factor and its ambient torus -/

set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Papers
open scoped TensorProduct CategoryTheory.MonObj
namespace HodgeLean.Foundations.Program.G34Native
variable {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
variable (a : Λ →+ Λ) (N : ℕ) (ha : ∀ x, a (a x) = N • a x) (hN : N ≠ 0)
variable (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
  (haF : F ≤ F.comap (b2_cplxMap a))
  (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q)
local instance comparisonLatticeFinite : Module.Finite ℤ (projectorLattice a N) :=
  Module.Finite.of_injective (projectorLattice a N).subtype Subtype.val_injective
local instance comparisonLatticeFree : Module.Free ℤ (projectorLattice a N) :=
  Module.Free.of_basis (Submodule.basisOfPid (Module.Free.chooseBasis ℤ Λ)
    (projectorLattice a N)).2
variable (φ : projectorLattice a N →+ projectorLattice a N)
  (hsq : ∀ x, φ (φ x) = (-3 : ℤ) • x)
  (hφ : projectorF a N F ≤ (projectorF a N F).comap (b2_cplxMap φ))

/-- The complex points of the constructed factor are its specified saturated period torus.
Source: Birkenhake–Lange, Theorem 4.5.1; `b5_thetaEquiv`. -/
def saturatedFactorTheta : b2_torus (projectorLattice a N) (projectorF a N F) ≃ₜ
    ComplexPoint (saturatedFactor a N ha hN F hF haF Q hQ φ hsq hφ).X :=
  b5_thetaEquiv _ _ (projectorWeightOne a N ha hN F hF haF) _
    (projectorRiemann a N F Q hQ)

/-- The map into the original torus uses the original integral inclusion.
Source: Birkenhake–Lange, §§5.3, 12.1; `saturatedTorusInclusion`. -/
def saturatedFactorToAmbient :
    ComplexPoint (saturatedFactor a N ha hN F hF haF Q hQ φ hsq hφ).X → b2_torus Λ F :=
  saturatedTorusInclusion a N F ∘ (saturatedFactorTheta a N ha hN F hF haF Q hQ φ hsq hφ).symm

/-- The constructed factor embeds in the original torus, with no finite kernel.
Source: Birkenhake–Lange, §§5.3, 12.1; `saturatedTorusInclusion_injective`. -/
theorem saturatedFactorToAmbient_injective :
    Function.Injective (saturatedFactorToAmbient a N ha hN F hF haF Q hQ φ hsq hφ) :=
  (saturatedTorusInclusion_injective a N ha F hF haF).comp
    (saturatedFactorTheta a N ha hN F hF haF Q hQ φ hsq hφ).symm.injective

/-- The embedded factor is the image of the very same group-ring numerator on the Jacobian.
Source: Birkenhake–Lange, §§5.3, 12.1; `saturatedTorusInclusion_range`. -/
theorem saturatedFactorToAmbient_range :
    Set.range (saturatedFactorToAmbient a N ha hN F hF haF Q hQ φ hsq hφ) =
      ((b2_torusHom F F a haF).range : Set (b2_torus Λ F)) := by
  rw [← saturatedTorusInclusion_range a N ha F haF hN]
  ext t
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨(saturatedFactorTheta a N ha hN F hF haF Q hQ φ hsq hφ).symm u, rfl⟩
  · rintro ⟨u, rfl⟩
    refine ⟨saturatedFactorTheta a N ha hN F hF haF Q hQ φ hsq hφ u, ?_⟩
    change saturatedTorusInclusion a N F
      ((saturatedFactorTheta a N ha hN F hF haF Q hQ φ hsq hφ).symm
        (saturatedFactorTheta a N ha hN F hF haF Q hQ φ hsq hφ u)) = _
    exact congrArg (saturatedTorusInclusion a N F)
      ((saturatedFactorTheta a N ha hN F hF haF Q hQ φ hsq hφ).symm_apply_apply u)

/-- The `(1,0)` count is the negative quadratic eigenpiece of the retained period filtration.
Source: Birkenhake–Lange, Theorem 1.4.1, §5.5; `b63g2_weil_h10`. -/
theorem saturatedFactor_h10 :
    g32h_h10 (saturatedFactor a N ha hN F hF haF Q hQ φ hsq hφ) =
      Module.finrank ℂ ↥(projectorF a N F ⊓
        Module.End.eigenspace (b2_cplxMap φ) (-HodgeBlocks.WeilAction.omegaC 3)) := by
  exact (b63g2_sixfold_h10 _ _ (projectorWeightOne a N ha hN F hF haF) _
    (projectorRiemann a N F Q hQ) φ hsq hφ).trans
      (b63g2_weil_h10 _ _ (projectorWeightOne a N ha hN F hF haF) _
        (projectorRiemann a N F Q hQ) 3 (by norm_num) φ hsq hφ)

/-- The `(0,1)` count is the positive quadratic eigenpiece of the retained period filtration.
Source: Birkenhake–Lange, Theorem 1.4.1, §5.5; `b63g2_weil_h01`. -/
theorem saturatedFactor_h01 :
    g32h_h01 (saturatedFactor a N ha hN F hF haF Q hQ φ hsq hφ) =
      Module.finrank ℂ ↥(projectorF a N F ⊓
        Module.End.eigenspace (b2_cplxMap φ) (HodgeBlocks.WeilAction.omegaC 3)) := by
  exact (b63g2_sixfold_h01 _ _ (projectorWeightOne a N ha hN F hF haF) _
    (projectorRiemann a N F Q hQ) φ hsq hφ).trans
      (b63g2_weil_h01 _ _ (projectorWeightOne a N ha hN F hF haF) _
        (projectorRiemann a N F Q hQ) 3 (by norm_num) φ hsq hφ)

end HodgeLean.Foundations.Program.G34Native
