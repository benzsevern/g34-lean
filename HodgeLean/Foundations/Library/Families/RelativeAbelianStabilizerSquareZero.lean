module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianScheme
public import HodgeLean.Ported.FLT.Definitions.Def_CerednikDrinfeld_QMModuli
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawTranslate
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawKernel
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorPowerComparison
import HodgeLean.Foundations.Library.Families.RelativeAbelianStabilizerSquareZeroProofs

/-! # Infinitesimal cancellation for a translation stabilizer

An invertible tensor exponent and stability across a square-zero quotient imply
stability of the original line.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open GoodReductionJacobian NeronModelInfra CerednikDrinfeld.QM

universe u

namespace HodgeLean.Foundations.Library.Families.RelativeAbelianStabilizerSquareZero

/-- Stability of an invertible tensor power cancels in the line obstruction to a
square-zero lift.
Source: Stacks Project (2026), Lemma 37.4.1 (Tag 0C6R), for the exact sequence of units
of a first-order thickening. -/
public theorem isInStabilizer_of_tensorPow_of_squareZero
    {B C C₀ : Type u}
    [CommRing B] [IsNoetherianRing B] [CommRing C] [CommRing C₀]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of B)} (L : RelativeGroupLaw B f)
    (hA : AbelianSchemePropertyBundle B f) (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    (m : ℕ) (hm : IsUnit (m : C)) (ψ : C →+* C₀)
    (hψ : Function.Surjective ψ) (hsq : RingHom.ker ψ ^ 2 = ⊥)
    (t : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of B)) (x : SchemeHomOver t f)
    (hx : L.IsInStabilizer (M.tensorPow m) t x)
    (hx₀ : L.IsInStabilizer M (Spec.map (CommRingCat.ofHom ψ) ≫ t)
      ⟨Spec.map (CommRingCat.ofHom ψ) ≫ x.1, by rw [Category.assoc, x.2]⟩) :
    L.IsInStabilizer M t x :=
  isInStabilizer_of_tensorPow_of_squareZero_aux L hA M hM m hm ψ hψ hsq t x hx hx₀

#print axioms isInStabilizer_of_tensorPow_of_squareZero

end HodgeLean.Foundations.Library.Families.RelativeAbelianStabilizerSquareZero
