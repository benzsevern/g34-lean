module

public import HodgeLean.Foundations.Library.Families.AbelianDeformTwistNormalizationProofs

/-! # The translation normalization of unit 16

Three statements for SM.b unit 16 (`generator_twist_comparison_coordinates`), stated so that the
unit 17 consumer `line_logDerivative_twist_coordinates_aux` can use the unit 6 identity
`line_logDerivative_eq_wedgeTwist`:

* piece 16c with the Čech isomorphism `eC` computed on representatives built from the
  derivative of right translation by tangent points;
* piece 16d statement 2 with the coefficient identification `c` fixed as the tangent-point
  identification;
* unit 16 with the twist coordinate normalized on those representatives (the hypothesis
  `htwist` of `line_logDerivative_eq_wedgeTwist` at `Q.twist`).

What is claimed: these three statements, each as an implication from its binders. What is not
claimed: the line normalization of piece 17b, the transport `hT` of the unit 17 consumer, any
formula for `eD` or for `comparison`, and any change to the statements of units 16, 16c and 16d,
which stay as they are. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct
open Stacks.CategoryTheory.CechComplex (inter)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformTwistNormalization

open AbelianDeformAffineCoordinatesProofs
  (commGroupOfPoints affineOver affineOverMap affineOpenOver)
open AbelianDeformCohomology (CechPullback structureCech structureSections)
open AbelianDeformGeneratorFacesSteps (IsCoefficientDifferential)
open AbelianDeformGluing (derivationCech derivationPresheaf)
open AbelianDeformMorphism (ComparisonMaps MorphismCover morphismCech)
open AbelianDeformPolarisation (Lie tangentPoint epsilonSection)
open AbelianDeformTangentCoordinates (coefficientFunctor)
open AbelianDeformTwistHandoff (TwistClosedFibre GeneratorTwistCoordinates)

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "CD[" f ";" π ";" K "]" => derivationCech (f ≫ σ[π]) (RingHom.ker π) K
local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local macro "fibreGroup[" G:term ", " L:term ", " h:term "]" : term =>
  `(@CommGrp.mk _ _ _ _ (Over.mk ($G).hom) ($L).grpObjOverMk $h)

/-- Piece 16c (`exists_closedFibre_generator_cochain_comparison`) for the closed fibre of a relative
group law `L` on `G` (commutative by `hcomm`), with the Čech isomorphism `eC` computed on
representatives. Let `w` be the coefficient whose evaluation on a section `b` of the unit chart is
`δ_v(b) • a`, where `δ_v(b)` is the `ε`-coefficient of `b` at the dual-number point
`tangentPoint G L v`. If a derivation 1-cochain `ξ` sends, on each pair `s` and affine `W`, a
section `h` to `y ⊗ a` with `φ^* y = x_s · d`, where `d` is the `ε`-coefficient of the translate of
`φ^* h` by right multiplication with that tangent point, then `eC` sends `ξ` to `x ⊗ w`. The sign is
`+`: the translate is `h + ε ∂_v h`, and the chart coordinates move a lift back to the unit by the
inverse point (model checks `translate_dualNumber_sign_check` and
`translate_dualNumber_sign_falsifier`, `AbelianDeformTwistNormalizationChecks`). The binders `hpv`
and `hopen` are inclusions of opens that always hold; they are quantified so that the statement
contains no proof terms. Consumer: the proof of
`exists_generatorTwistCoordinates_translationNormalized` (this file), where it replaces piece 16c in
the unit 16 assembly. Source: G34 v1.5, §2.1 `subsec:moduli` (TeX l.149) and Theorem `thm:transfer`
(TeX l.364-371), whose deformation step these coordinates serve (locations checked against source;
the paper does not write the cochain formula); SGA 3 (Demazure–Grothendieck, 1970 edition), Exp. II,
§3 and 4.11 (invariant derivations of a group scheme; citation not checked against the text). -/
theorem exists_closedFibre_generator_cochain_comparison_tangentTranslation
    {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (G : Over (Spec (CommRingCat.of k))) (L : RelativeGroupLaw k G.hom)
    (hcomm : letI := L.grpObjOverMk; IsCommMonObj (Over.mk G.hom))
    [(fibreGroup[G, L, hcomm]).X.left.IsSeparated] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (φ : (fibreGroup[G, L, hcomm]).X.left ⟶ X)
    (hφ : IsPullback φ (fibreGroup[G, L, hcomm]).X.hom p (σ[(ρ : S →+* k)]))
    (m : X ⟶ X) (hm : m ≫ p = p)
    (m₀ : (fibreGroup[G, L, hcomm]).X ⟶ (fibreGroup[G, L, hcomm]).X)
    (hm₀ : m₀.left ≫ φ = φ ≫ m)
    {K : X.OrderedAffineCover} (F : MorphismCover m K K)
    (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    (T : ComparisonMaps (p := p) (q := p) m hm I F)
    (refinement : CechPullback (𝟙 (fibreGroup[G, L, hcomm]).X)
      (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K)
      (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover))
    (generator : CechPullback m₀
      (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K)
      (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover))
    (hrefinement : refinement.chart = F.source.index) (hgenerator : generator.chart = F.target)
    {U : (fibreGroup[G, L, hcomm]).X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
      Γ((fibreGroup[G, L, hcomm]).X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) (fibreGroup[G, L, hcomm])
        affineOverMap ((Algebra.ofId k A).comp ε) ≫
          affineOpenOver (fibreGroup[G, L, hcomm]).X hU = 1)
    (coordinates : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
      AugmentationDerivationCoordinates (I := I) ε)
    (τ : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
      coordinates.coefficients ⟶ coordinates.coefficients)
    (hτ : IsCoefficientDifferential (fibreGroup[G, L, hcomm]) m₀ hU ε hunit coordinates τ) :
    letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
    let K₀ := AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K
    let E := (coefficientFunctor (ρ : S →+* k) coordinates.coefficients).mapHomologicalComplex
      (ComplexShape.up ℕ)
    let eτ := (NatTrans.mapHomologicalComplex
      (Functor.whiskerRight ((MonoidalCategory.tensoringRight (ModuleCat.{u} k)).map τ)
        (ModuleCat.restrictScalars (ρ : S →+* k))) (ComplexShape.up ℕ)).app
      (structureCech (fibreGroup[G, L, hcomm]).X
        (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover))
    ∃ (eC : derivationCech p I K ≅ E.obj (structureCech (fibreGroup[G, L, hcomm]).X K₀))
      (eD : morphismCech (p := p) (q := p) m I F ≅ E.obj (structureCech
        (fibreGroup[G, L, hcomm]).X
        (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover))),
      T.source ≫ eD.hom = eC.hom ≫ (E.map refinement.cochain ≫ eτ) ∧
      T.target ≫ eD.hom = eC.hom ≫ E.map generator.cochain ∧
      ∀ (x : (structureCech (fibreGroup[G, L, hcomm]).X K₀).X 1) (v : Lie G L) (a : I)
        (w : coordinates.coefficients),
        (∀ (hpv : ⊤ ≤ (tangentPoint G L v).val ⁻¹ᵁ U)
            (b : Γ((fibreGroup[G, L, hcomm]).X.left, U)),
          coordinates.evaluate b w =
            ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).hom.hom
              (((tangentPoint G L v).val.appLE U ⊤ hpv).hom b)).snd • a) →
        ∀ ξ : (derivationCech p I K).X 1,
          (∀ (s : Fin 2 → K.ι)
              (W : {W : X.Opens // W ≤ inter K.U s ∧ IsAffineOpen W})
              (hW : φ ⁻¹ᵁ W.val ≤ inter K₀.U s)
              (h y : Γ(X, W.val)) (d : Γ((fibreGroup[G, L, hcomm]).X.left, φ ⁻¹ᵁ W.val))
              (hopen : pullback.fst G.hom (SquareZero.toBase k k) ⁻¹ᵁ (φ ⁻¹ᵁ W.val) ≤
                L.mulRight (SquareZero.toBase k k)
                  ⟨(tangentPoint G L v).val, (tangentPoint G L v).property.1⟩ ⁻¹ᵁ
                    (φ ⁻¹ᵁ W.val)),
              (let pv := tangentPoint G L v
                let proj := pullback.fst G.hom (SquareZero.toBase k k)
                let tr := L.mulRight (SquareZero.toBase k k) ⟨pv.val, pv.property.1⟩
                let U₀ := φ ⁻¹ᵁ W.val
                (tr.appLE U₀ (proj ⁻¹ᵁ U₀) hopen).hom ((φ.app W.val).hom h) =
                  (proj.app U₀).hom ((φ.app W.val).hom h) +
                    epsilonSection G (proj ⁻¹ᵁ U₀) * (proj.app U₀).hom d) →
              (φ.app W.val).hom y =
                ((fibreGroup[G, L, hcomm]).X.left.presheaf.map (homOfLE hW).op).hom
                  ((cechπ K₀.U (structureSections (fibreGroup[G, L, hcomm]).X) 1 s).hom x) * d →
              letI := sectionAlg p W.val
              ((cechπ K.U (derivationPresheaf p I) 1 s).hom ξ).val W h = y ⊗ₜ[S] a) →
          (eC.hom.f 1).hom ξ = x ⊗ₜ[k] w :=
  exists_closedFibre_generator_cochain_comparison_tangentTranslation_aux ρ I hI G L hcomm p φ hφ
    m hm m₀ hm₀ F hAffine T refinement generator hrefinement hgenerator hU ε hunit coordinates τ hτ

/-- Piece 16d, statement 2 (`exists_coefficients_iso_lie_rTensor`) with the identification
fixed: some `c : coefficients ≅ Lie G L ⊗[k] I` carries every coefficient form of the
differential of `g` to `D ⊗ id`, and `c w = v ⊗ a` exactly when the evaluation of `w` on every
section `b` of the unit chart is `δ_v(b) • a`, with `δ_v(b)` the `ε`-coefficient of `b` at the
dual-number point `tangentPoint G L v`. So `c` is the tangent-point identification, the one
that `exists_closedFibre_generator_cochain_comparison_tangentTranslation` (this file) uses for
`w`. The binder `hpv` is an inclusion of opens that always holds (the chart contains the unit).
Consumer: the proof of `exists_generatorTwistCoordinates_translationNormalized` (this file),
where it replaces piece 16d statement 2 in the unit 16 assembly.
Source: G34 v1.5, §2.1 `subsec:moduli` (TeX l.149, closed-fibre tangent) and Theorem
`thm:transfer` (TeX l.364-371, the deformation step it serves; locations checked against
source); SGA 3 (Demazure–Grothendieck, 1970 edition), Exp. II, §3 and 4.11 (Lie algebra as
derivations at the unit; citation not checked against the text); FLT port at 6e837e75,
`Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace` (tangent-point coordinates). -/
theorem exists_coefficients_iso_lie_rTensor_tangentPoint
    {k I : Type u} [Field k] [AddCommGroup I] [Module k I]
    (G : Over (Spec (CommRingCat.of k))) (L : RelativeGroupLaw k G.hom)
    (hcomm : letI := L.grpObjOverMk; IsCommMonObj (Over.mk G.hom))
    (g : G ⟶ G) (D : Lie G L →ₗ[k] Lie G L)
    (hD : ∀ v, (tangentPoint G L (D v)).val = (tangentPoint G L v).val ≫ g.left)
    {U : (fibreGroup[G, L, hcomm]).X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
      Γ((fibreGroup[G, L, hcomm]).X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) (fibreGroup[G, L, hcomm])
        affineOverMap ((Algebra.ofId k A).comp ε) ≫
          affineOpenOver (fibreGroup[G, L, hcomm]).X hU = 1)
    (coordinates : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
      AugmentationDerivationCoordinates (I := I) ε) :
    letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
    ∃ c : coordinates.coefficients ≅ ModuleCat.of k (Lie G L ⊗[k] I),
      (∀ τ : coordinates.coefficients ⟶ coordinates.coefficients,
        IsCoefficientDifferential (fibreGroup[G, L, hcomm]) (Over.homMk g.left (Over.w g))
          hU ε hunit coordinates τ →
        τ ≫ c.hom = c.hom ≫ ModuleCat.ofHom (LinearMap.rTensor I D)) ∧
      ∀ (v : Lie G L) (a : I) (w : coordinates.coefficients),
        c.hom.hom w = v ⊗ₜ[k] a ↔
          ∀ (hpv : ⊤ ≤ (tangentPoint G L v).val ⁻¹ᵁ U)
            (b : Γ((fibreGroup[G, L, hcomm]).X.left, U)),
            coordinates.evaluate b w =
              ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).hom.hom
                (((tangentPoint G L v).val.appLE U ⊤ hpv).hom b)).snd • a :=
  exists_coefficients_iso_lie_rTensor_tangentPoint_aux G L hcomm g D hD hU ε hunit coordinates

/-- Unit 16 with the translation normalization (producer N2 of the unit 17 consumer): the
generator twist coordinates exist with `twist` normalized on the derivation cocycles that the
tangent-point translations give. For a closed-fibre 1-cycle `x`, `v ∈ Lie` and `a ∈ ker π`, a
derivation 1-cycle `ξ` whose component on each pair `P.index ∘ t` and affine `W` sends `h` to
`y ⊗ a`, with `P.reduction^* y = x_t · d` and `d` the `ε`-coefficient of the translate of
`P.reduction^* h` by the tangent point of `v`, has `twist [ξ] = ([x] ⊗ v) ⊗ a`. This is the
hypothesis `htwist` of `line_logDerivative_eq_wedgeTwist` (`AbelianDeformTwistLineSteps`) at
`Q.twist`, with the inclusion `hopen` quantified in place of `TranslationCocycle.opens_eq`. Its
conclusion implies `generator_twist_comparison_coordinates` (`AbelianDeformTwistHandoff`), which
stays unchanged. Consumer: `line_logDerivative_twist_coordinates_aux`
(`AbelianDeformTwistHandoffProofs.lean`, unit 17), as `hN2` of
`logDerivative_twist_coordinates_of_normalized_check` (`AbelianDeformTwistLineStepsOpenChecks`).
Source: G34 v1.5, §2.1 `subsec:moduli` (TeX l.149) and Theorem `thm:transfer` (TeX l.364-371),
whose deformation step these coordinates serve (locations checked against source; the paper does
not write the cocycle computation). -/
theorem exists_generatorTwistCoordinates_translationNormalized
    {k R' R : Type u} [Field k] [CommRing R'] [CommRing R] [Algebra k R'] [Algebra k R]
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsProper f]
    [GeometricallyIntegral f]
    (j : X ⟶ X) (hj : j ≫ f = f)
    {K : X.OrderedAffineCover} (F : MorphismCover j K K)
    (T : ComparisonMaps j
      ((Category.assoc j f σ[(π : R' →+* R)]).symm.trans
        (congrArg (· ≫ σ[(π : R' →+* R)]) hj)) (RingHom.ker (π : R' →+* R)) F)
    (P : TwistClosedFibre (ρ : R →+* k) f j K)
    (hMon : letI := P.group.grpObjOverMk
      IsMonHom (Over.homMk P.generator.left (Over.w P.generator) :
        Over.mk P.fibre.hom ⟶ Over.mk P.fibre.hom)) :
    letI : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
    ∃ Q : GeneratorTwistCoordinates (π : R' →+* R) (ρ : R →+* k) f j hj T P,
      ∀ (x : (structureCech P.fibre P.cover).cycles 1) (v : Lie P.fibre P.group)
        (a : RingHom.ker (π : R' →+* R)) (ξ : CD[f; (π : R' →+* R); K].cycles 1),
        (∀ (t : Fin 2 → P.cover.ι)
            (W : {W : X.Opens // W ≤ inter K.U (P.index ∘ t) ∧ IsAffineOpen W})
            (hW : P.reduction ⁻¹ᵁ W.val ≤ inter P.cover.U t)
            (h y : Γ(X, W.val)) (d : Γ(P.fibre.left, P.reduction ⁻¹ᵁ W.val))
            (hopen : pullback.fst P.fibre.hom (SquareZero.toBase k k) ⁻¹ᵁ
                (P.reduction ⁻¹ᵁ W.val) ≤
              P.group.mulRight (SquareZero.toBase k k)
                ⟨(tangentPoint P.fibre P.group v).val,
                  (tangentPoint P.fibre P.group v).property.1⟩ ⁻¹ᵁ (P.reduction ⁻¹ᵁ W.val)),
            (let pv := tangentPoint P.fibre P.group v
              let proj := pullback.fst P.fibre.hom (SquareZero.toBase k k)
              let tr := P.group.mulRight (SquareZero.toBase k k) ⟨pv.val, pv.property.1⟩
              let U₀ := P.reduction ⁻¹ᵁ W.val
              (tr.appLE U₀ (proj ⁻¹ᵁ U₀) hopen).hom ((P.reduction.app W.val).hom h) =
                (proj.app U₀).hom ((P.reduction.app W.val).hom h) +
                  epsilonSection P.fibre (proj ⁻¹ᵁ U₀) * (proj.app U₀).hom d) →
            (P.reduction.app W.val).hom y =
              (P.fibre.left.presheaf.map (homOfLE hW).op).hom
                ((cechπ P.cover.U (structureSections P.fibre) 1 t).hom
                  (((structureCech P.fibre P.cover).iCycles 1).hom x)) * d →
            letI := sectionAlg (f ≫ σ[(π : R' →+* R)]) W.val
            ((cechπ K.U (derivationPresheaf (f ≫ σ[(π : R' →+* R)])
                (RingHom.ker (π : R' →+* R))) 1 (P.index ∘ t)).hom
                ((CD[f; (π : R' →+* R); K].iCycles 1).hom ξ)).val W h =
              y ⊗ₜ[R'] a) →
        Q.twist ((CD[f; (π : R' →+* R); K].homologyπ 1).hom ξ) =
          (((structureCech P.fibre P.cover).homologyπ 1).hom x ⊗ₜ[k] v) ⊗ₜ[k] a :=
  exists_generatorTwistCoordinates_translationNormalized_aux π ρ hπ hsmall f j hj F T P hMon

#print axioms exists_closedFibre_generator_cochain_comparison_tangentTranslation
#print axioms exists_coefficients_iso_lie_rTensor_tangentPoint
#print axioms exists_generatorTwistCoordinates_translationNormalized

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformTwistNormalization
