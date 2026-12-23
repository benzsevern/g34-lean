module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotientProofs

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-! # Evaluate the universal Grassmannian quotient in the degree twist

Implication from degree-section comparison and relative generation after base
change to identification of the quotient of the twist. Chart flatness and
classification by pullback are further steps.
-/

/-- Pulling back the coefficient ideal agrees with taking coefficients after
pulling back the map into a line module.
Source: EGA I, §1.3 and §9.7.3, base change of quasi-coherent modules and equations. -/
theorem coefficientIdealOfModuleMap_comap
    {X Y : Scheme.{0}} (g : X ⟶ Y) {K L : Y.Modules} (v : K ⟶ L)
    (hK : K.IsQuasicoherent) (hL : f5_IsLocallyFreeOfRank 1 L) :
    (coefficientIdealOfModuleMap v).comap g =
      coefficientIdealOfModuleMap ((Scheme.Modules.pullback g).map v) :=
  coefficientIdealOfModuleMap_comap_aux g v hK hL

/-- Compare the evaluated Grassmannian quotient with the given twisted restriction
after arbitrary base change using degree sections and relative kernel generation.
Source: Nitsure, Construction of Hilbert and Quot Schemes, §5, diagram (**)
and its reconstruction argument. -/
theorem grassmannianLocusTwistQuotient_baseChange
    {n d k : ℕ} {H T : Over (Spec ↧ℂ)}
    (i : H ⟶ projectiveDegreeGrassmannian n d k) (f : T ⟶ H)
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData) :
    let p := pullback.snd (degreeProjectiveSpace n).hom T.hom
    let q := hilbertTwistRestriction J (projectiveDegreeTwist n d)
    IsIso (projectiveDegreeSectionComparison n d T) →
    Epi ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q)) →
    f5sheaf_QuotIso
      (f5sheaf_pb f.left (grassmannianLocusSectionQuotient i))
      (projectiveDegreeSectionComparison n d T ≫ (Scheme.Modules.pushforward p).map q) →
    f5sheaf_QuotIso
      (hilbertTwistRestriction
        ((grassmannianLocusDegreeIdeal i).comap (productMap (degreeProjectiveSpace n) f))
        (projectiveDegreeTwist n d))
      q :=
  grassmannianLocusTwistQuotient_baseChange_aux i f J

example
    {n d k : ℕ} {H T : Over (Spec ↧ℂ)}
    (i : H ⟶ projectiveDegreeGrassmannian n d k) (f : T ⟶ H)
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData) :
    let p := pullback.snd (degreeProjectiveSpace n).hom T.hom
    let q := hilbertTwistRestriction J (projectiveDegreeTwist n d)
    IsIso (projectiveDegreeSectionComparison n d T) →
    Epi ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q)) →
    f5sheaf_QuotIso
      (f5sheaf_pb f.left (grassmannianLocusSectionQuotient i))
      (projectiveDegreeSectionComparison n d T ≫ (Scheme.Modules.pushforward p).map q) →
    f5sheaf_QuotIso
      (hilbertTwistRestriction
        ((grassmannianLocusDegreeIdeal i).comap (productMap (degreeProjectiveSpace n) f))
        (projectiveDegreeTwist n d))
      q :=
  grassmannianLocusTwistQuotient_baseChange i f J

/-- The fibre of the evaluated quotient is the given twisted restriction
quotient when its degree sections identify the point and generate the kernel.
Source: Nitsure, Construction of Hilbert and Quot Schemes, §5, diagram (**)
and its reconstruction argument. -/
theorem grassmannianLocusTwistQuotient_fibre {n d k : ℕ} {H : Over (Spec ↧ℂ)}
    (i : H ⟶ projectiveDegreeGrassmannian n d k) (y : H.left)
    (J : (Product (degreeProjectiveSpace n)
      (Over.mk (H.left.fromSpecResidueField y ≫ H.hom))).IdealSheafData) :
    let T := Over.mk (H.left.fromSpecResidueField y ≫ H.hom)
    let f : T ⟶ H := Over.homMk (H.left.fromSpecResidueField y) rfl
    let p := pullback.snd (degreeProjectiveSpace n).hom T.hom
    let q := hilbertTwistRestriction J (projectiveDegreeTwist n d)
    IsIso (projectiveDegreeSectionComparison n d T) →
    Epi ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q)) →
    f5sheaf_QuotIso (f5sheaf_pb f.left (grassmannianLocusSectionQuotient i))
      (projectiveDegreeSectionComparison n d T ≫ (Scheme.Modules.pushforward p).map q) →
    f5sheaf_QuotIso
      (hilbertTwistRestriction ((grassmannianLocusDegreeIdeal i).comap
        (productMap (degreeProjectiveSpace n) f)) (projectiveDegreeTwist n d))
      q := by
  intro T f
  exact grassmannianLocusTwistQuotient_baseChange (T := T) i f J

example {n d k : ℕ} {H : Over (Spec ↧ℂ)}
    (i : H ⟶ projectiveDegreeGrassmannian n d k) (y : H.left)
    (J : (Product (degreeProjectiveSpace n)
      (Over.mk (H.left.fromSpecResidueField y ≫ H.hom))).IdealSheafData) :
    let T := Over.mk (H.left.fromSpecResidueField y ≫ H.hom)
    let f : T ⟶ H := Over.homMk (H.left.fromSpecResidueField y) rfl
    let p := pullback.snd (degreeProjectiveSpace n).hom T.hom
    let q := hilbertTwistRestriction J (projectiveDegreeTwist n d)
    IsIso (projectiveDegreeSectionComparison n d T) →
    Epi ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q)) →
    f5sheaf_QuotIso (f5sheaf_pb f.left (grassmannianLocusSectionQuotient i))
      (projectiveDegreeSectionComparison n d T ≫ (Scheme.Modules.pushforward p).map q) →
    f5sheaf_QuotIso
      (hilbertTwistRestriction ((grassmannianLocusDegreeIdeal i).comap
        (productMap (degreeProjectiveSpace n) f)) (projectiveDegreeTwist n d))
      q :=
  grassmannianLocusTwistQuotient_fibre i y J

namespace GrassmannianDegreeQuotientProofs

/-- The projective degree twist remains a line module on the product.
Source: EGA II, §2.5, the twisting invertible sheaf on projective space. -/
theorem productDegreeTwist_line (n d : ℕ) (T : Over (Spec ↧ℂ)) :
    f5_IsLocallyFreeOfRank 1
      ((Scheme.Modules.pullback (pullback.fst (degreeProjectiveSpace n).hom T.hom)).obj
        (projectiveDegreeTwist n d)) :=
  productDegreeTwist_line_aux n d T

example
    (n d : ℕ) (T : Over (Spec ↧ℂ)) :
    f5_IsLocallyFreeOfRank 1
      ((Scheme.Modules.pullback (pullback.fst (degreeProjectiveSpace n).hom T.hom)).obj
        (projectiveDegreeTwist n d)) :=
  productDegreeTwist_line n d T

/-- Pulling the kernel of the relative degree restriction back to the product
gives a quasi-coherent module.
Source: Stacks Project, Tag 01LA, kernels and pullbacks of quasi-coherent modules. -/
theorem pulledDegreeRestrictionKernel_quasicoherent
    {n d : ℕ} {T : Over (Spec ↧ℂ)}
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData) :
    let p := pullback.snd (degreeProjectiveSpace n).hom T.hom
    let q := hilbertTwistRestriction J (projectiveDegreeTwist n d)
    ((Scheme.Modules.pullback p).obj (kernel ((Scheme.Modules.pushforward p).map q))).IsQuasicoherent :=
  pulledDegreeRestrictionKernel_quasicoherent_aux J

example
    {n d : ℕ} {T : Over (Spec ↧ℂ)}
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData) :
    let p := pullback.snd (degreeProjectiveSpace n).hom T.hom
    let q := hilbertTwistRestriction J (projectiveDegreeTwist n d)
    ((Scheme.Modules.pullback p).obj (kernel ((Scheme.Modules.pushforward p).map q))).IsQuasicoherent :=
  pulledDegreeRestrictionKernel_quasicoherent J

/-- Transport the coefficient ideal from the locus to the degree kernel on the new base.
Source: Nitsure, Construction of Hilbert and Quot Schemes, §5, diagram (**). -/
theorem pullback_locusDegreeIdeal_eq_evaluatedKernel
    {n d k : ℕ} {H T : Over (Spec ↧ℂ)}
    (i : H ⟶ projectiveDegreeGrassmannian n d k) (f : T ⟶ H) :
    let p := pullback.snd (degreeProjectiveSpace n).hom T.hom
    let r := pullback.fst (degreeProjectiveSpace n).hom T.hom
    (grassmannianLocusDegreeIdeal i).comap (productMap (degreeProjectiveSpace n) f) =
      coefficientIdealOfModuleMap
        ((Scheme.Modules.pullback p).map
            (kernel.ι (f5sheaf_pb f.left (grassmannianLocusSectionQuotient i))) ≫
          (f5sheaf_pullbackFreeIso p (Fin (projectiveDegreeRank n d))).hom ≫
          f5sheaf_pb r (projectiveDegreeEvaluation n d)) :=
  pullback_locusDegreeIdeal_eq_evaluatedKernel_aux i f

example
    {n d k : ℕ} {H T : Over (Spec ↧ℂ)}
    (i : H ⟶ projectiveDegreeGrassmannian n d k) (f : T ⟶ H) :
    let p := pullback.snd (degreeProjectiveSpace n).hom T.hom
    let r := pullback.fst (degreeProjectiveSpace n).hom T.hom
    (grassmannianLocusDegreeIdeal i).comap (productMap (degreeProjectiveSpace n) f) =
      coefficientIdealOfModuleMap
        ((Scheme.Modules.pullback p).map
            (kernel.ι (f5sheaf_pb f.left (grassmannianLocusSectionQuotient i))) ≫
          (f5sheaf_pullbackFreeIso p (Fin (projectiveDegreeRank n d))).hom ≫
          f5sheaf_pb r (projectiveDegreeEvaluation n d)) :=
  pullback_locusDegreeIdeal_eq_evaluatedKernel i f

end GrassmannianDegreeQuotientProofs

end HodgeLean.Foundations.Library.Hilbert
