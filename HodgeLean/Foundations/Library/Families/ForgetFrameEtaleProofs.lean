module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaAdaptedFrame
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianSchemeOfType
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeLean.Foundations.Library.Families.ForgetFrameEtaleSteps
import HodgeLean.Foundations.Library.Families.ForgetFrameEtaleLocal
import HodgeLean.Foundations.Library.Families.ForgetFramePointAction
import HodgeLean.Foundations.Library.Families.ForgetFrameTorsorCriterion

@[expose] public section

/-! # Proof of étaleness for the forget-frame map -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families

/-- Proof of `forgetFrame_etale`. Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.2 subsec:moduli l.150 (checked against
source); FLT port at 6e837e75,
`AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isClosedImmersion_iff_isThetaAdapted` (statement checked against
source); Mumford, "On the equations defining abelian varieties I", Invent. Math. 1 (1966), §1 (theta groups, Schrödinger
representation) (citation not checked against the text). -/
theorem forgetFrame_etale_aux {g N n : ℕ} (hn : 3 ≤ n) (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {H : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH}
    (hH : FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH)
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H) (hιc : IsClosedImmersion ι)
    (hιθ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S),
      X.IsThetaAdapted δ e ↔ ∃ y : Spec (CommRingCat.of S) ⟶ Hθ, y ≫ ι = (ptH S s X).1)
    {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt)
    (c : Over.mk (ι ≫ πH) ⟶ Over.mk πM)
    (hc : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ c.left = (pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1) :
    Etale c.left := by
  exact ThetaModuliSmooth.forgetFrame_etale_of_isTorsor_of_affineLocalSection
    (ThetaModuliSmooth.forgetFrame_isTorsor_of_targets
      ThetaModuliSmooth.isIso_sigmaDesc_of_free_of_locallyTransitive_of_cover
      ThetaModuliSmooth.forgetFrame_pointAction_of_flt)
    ThetaModuliSmooth.forgetFrame_affineLocalSection hn δ e hH ι hιc hιθ hM c hc

end HodgeLean.Foundations.Library.Families
