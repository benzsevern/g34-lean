module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningRanksDefs
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningClosedRestriction
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningClosedRestrictionSteps
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningImmersionSteps
import HodgeLean.Foundations.Library.BaseChange.ProjectivePullbackSnd
import HodgeLean.Foundations.Library.BaseChange.ResidueFibreSections
import HodgeLean.Foundations.Program.G32Native.PolynomialProjProjective

/-! # Statement: high-twist base change along a closed immersion of bases (B6, closed half)

The target of `projectiveFlattening_ambientBaseChangeEventually_of_closedImmersion`
(`ProjectiveFlatteningClosedBaseChange.lean`). Body: the generic step
`ProjectiveFlatteningClosedRestrictionSteps.pushforwardBaseChangeMap_isIso_of_sectionUnit`
(a closed immersion into an affine base; the comparison read on global sections), fed by the two
high-twist section statements `projectiveFlattening_closedRestriction_surjective` and
`projectiveFlattening_closedRestriction_kernel` (`ProjectiveFlatteningClosedRestriction.lean`),
with quasi-coherence of the direct images from projectivity of `ℙⁿ_S → S` and `ℙⁿ_T → T`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

namespace ProjectiveFlatteningClosedBaseChangeProofs

/-- Proof of `projectiveFlattening_ambientBaseChangeEventually_of_closedImmersion`: the
section statements give, from the larger of their two bounds on, a surjective global section unit
whose zeros lie in `ker(Γ(S) → Γ(T)) • Γ(F)`, and the generic step turns that into invertibility
of the comparison. -/
theorem projectiveFlattening_ambientBaseChangeEventually_of_closedImmersion_aux
    (n : ℕ) {S T : Over (Spec ↧ℂ)}
    [IsAffine S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (g : T ⟶ S) [IsClosedImmersion g.left] :
    ∃ D : ℕ, ∀ d ≥ D,
      let X := degreeProjectiveSpace n
      let p := Limits.pullback.snd X.hom S.hom
      let q := Limits.pullback.snd X.hom T.hom
      let F := (Scheme.Modules.pushforward J.subschemeι).obj
        ((Scheme.Modules.pullback (J.subschemeι ≫ Limits.pullback.fst X.hom S.hom)).obj
          (projectiveDegreeTwist n d))
      IsIso (Scheme.Modules.pushforwardBaseChangeMap p q (productMap X g) g.left
        (HodgeLean.Foundations.Curves.Picard.LineBundles.productMap_isPullback X g).w.symm F) := by
  obtain ⟨D₁, hD₁⟩ := projectiveFlattening_closedRestriction_surjective n J g
  obtain ⟨D₂, hD₂⟩ := projectiveFlattening_closedRestriction_kernel n J g
  refine ⟨max D₁ D₂, fun d hd => ?_⟩
  have h₁ := hD₁ d (le_trans (le_max_left D₁ D₂) hd)
  have h₂ := hD₂ d (le_trans (le_max_right D₁ D₂) hd)
  intro X p q F
  have : IsProjective (degreeProjectiveSpace n).hom :=
    HodgeLean.Foundations.Program.g32l4_polynomialProj_isProjective ℂ n
  have : IsProjective p := HodgeLean.Foundations.Library.BaseChange.projective_pullback_snd _ _
  have : IsProper p := IsProjective.isProper
  have : IsProjective q := HodgeLean.Foundations.Library.BaseChange.projective_pullback_snd _ _
  have : IsProper q := IsProjective.isProper
  have : F.IsQuasicoherent :=
    (ProjectiveFlatteningImmersionSteps.ambientTwist_pullback_isQuasicoherent n d J
      (productMap X g)).1
  have : ((Scheme.Modules.pullback (productMap X g)).obj F).IsQuasicoherent :=
    (ProjectiveFlatteningImmersionSteps.ambientTwist_pullback_isQuasicoherent n d J
      (productMap X g)).2
  exact ProjectiveFlatteningClosedRestrictionSteps.pushforwardBaseChangeMap_isIso_of_sectionUnit
    p q (productMap X g) g.left _ F
    (Scheme.Modules.pushforward_isQuasicoherent_of_qcqs p F)
    (Scheme.Modules.pushforward_isQuasicoherent_of_qcqs q _) h₁ h₂

#print axioms projectiveFlattening_ambientBaseChangeEventually_of_closedImmersion_aux

end ProjectiveFlatteningClosedBaseChangeProofs

end HodgeLean.Foundations.Library.Hilbert
