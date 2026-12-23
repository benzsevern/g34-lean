module

public import HodgeLean.Foundations.Program.G34Native.FactorColumnPolarization

@[expose] public section

/-! # Pairing rows of a general saturated projector model -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Papers HodgeLean.Foundations
open HodgeLean.Foundations.Symplectic
open scoped TensorProduct CategoryTheory.MonObj
namespace HodgeLean.Foundations.Program.G34Native
variable {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
variable (a : Λ →+ Λ) (N : ℕ) (ha : ∀ x, a (a x) = N • a x) (hN : N ≠ 0)
variable (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
  (haF : F ≤ F.comap (b2_cplxMap a))
  (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q)

local instance saturatedRowsLatticeFinite : Module.Finite ℤ (projectorLattice a N) :=
  Module.Finite.of_injective (projectorLattice a N).subtype Subtype.val_injective
local instance saturatedRowsLatticeFree : Module.Free ℤ (projectorLattice a N) :=
  Module.Free.of_basis (Submodule.basisOfPid (Module.Free.chooseBasis ℤ Λ)
    (projectorLattice a N)).2

variable (φ : projectorLattice a N →+ projectorLattice a N)
  (hsq : ∀ x, φ (φ x) = (-3 : ℤ) • x)
  (hφ : projectorF a N F ≤ (projectorF a N F).comap (b2_cplxMap φ))


/-- The inverse polarization on the original marked rows of a saturated factor
retains the ambient integral pairing.
Source: Birkenhake–Lange, Complex Abelian Varieties, §§4.1–4.2, 5.3, 12.1. -/
theorem saturatedFactor_pairing_rows (x y : projectorLattice a N) :
    let X := saturatedFactor a N ha hN F hF haF Q hQ φ hsq hφ;
    let P := saturatedFactorH1 a N ha hN F hF haF Q hQ φ hsq hφ;
    let row := (fun z : projectorLattice a N =>
      (Int.castAddHom ℚ).comp ((projectorQ a N Q) z).toAddMonoidHom);
    polarizationForm («η» := X.pol) (torusCohomology_cupProductOf X.X)
      (saturatedFactor_nondegenerate a N ha hN F hF haF Q hQ φ hsq hφ)
      (P.symm (row x)) (P.symm (row y)) = (Q x y : ℚ) := by
  dsimp only [saturatedFactorH1, saturatedFactorMark, saturatedFactor, b63g2_sixfold]
  exact thetaModel_pairing_rows (projectorLattice a N) (projectorF a N F)
    (projectorWeightOne a N ha hN F hF haF) (projectorQ a N Q)
    (projectorRiemann a N F Q hQ) x y

end HodgeLean.Foundations.Program.G34Native
