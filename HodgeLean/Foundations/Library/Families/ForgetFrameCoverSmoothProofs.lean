module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaAdaptedFrame
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianSchemeOfType
public import HodgeLean.Foundations.Library.Families.ForgetFrameCoverSmoothComp
import HodgeLean.Foundations.Library.Families.ArtinianLiftingCriterionTargetChecks
import HodgeLean.Foundations.Library.Families.ThetaModuliSmooth
import HodgeLean.Foundations.Library.Families.ThetaModuliSmoothUnique
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftTheta

@[expose] public section

/-! # Smoothness of the theta-type fine moduli from the S1 lifts

The composition handles both the product equality and the empty-moduli case when the equality fails.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families

/-- Proof of `thetaTypeFineModuli_smooth`. Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.150
(ℳ smooth; checked against source); Mumford, *Geometric Invariant Theory*, 3rd ed. (1994), Thm. 7.9 and §6.3
(citation not checked against the text); Oort, "Finite group schemes, local moduli for abelian varieties, and
lifting problems", Compositio Math. 23 (1971), §2 (citation not checked against the text). -/
theorem thetaTypeFineModuli_smooth_aux {g N n : ℕ} (hn : 3 ≤ n) (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt) :
    Smooth πM :=
  ThetaModuliSmooth.thetaTypeFineModuli_smooth_aux_of_targets hn δ
    ArtinianLiftingCriterionTargetChecks.formallySmooth_stalkMap_of_forall_small_lift_target_check
    (WeilModuliSmallLiftTheta.thetaTypeLocally_of_frame_lift
      WeilModuliSmallLiftTheta.thetaAdaptedFrame_lift_of_sq_eq_bot)
    ThetaModuliSmooth.polarisedAbelianScheme_lift_of_abelian_lift
    (ThetaModuliSmooth.abelianSmallLifts_of_targets
      (ThetaModuliSmooth.abelianScheme_smallLift g (N + 1) n) (ThetaModuliSmooth.lineBundle_smallLift g (N + 1) n))
    ThetaModuliSmooth.satisfying_isFineModuli_unique hM

#print axioms thetaTypeFineModuli_smooth_aux

end HodgeLean.Foundations.Library.Families
