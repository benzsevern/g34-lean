module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorComparisonSteps
public import HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoffDefs
import all HodgeLean.Foundations.Library.Families.AbelianDeformAffineCoordinatesProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorPackagingStepsProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformTwistNormalizationStepsProofs
import HodgeLean.Foundations.Library.Families.AbelianDeformTwistNormalizationFormulaProofs
import HodgeLean.Foundations.Library.Families.AbelianDeformTwistNormalizationChartProofs
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorPackagingSteps
import HodgeLean.Foundations.Library.Families.AbelianDeformDoublingComparison
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyVanishingDefs
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCoordinates
import HodgeLean.Foundations.Library.BundleThom.SubcomplexChainIntersectionPullbackHelpers
import Mathlib.AlgebraicGeometry.Group.Abelian

/-! Proofs for the translation normalization of unit 16 (SM.b): the generator cochain
comparison of piece 16c on representatives built from the tangent-point translations, the
coefficient identification of piece 16d as the tangent-point identification, and the unit 16
twist coordinates normalized on those representatives. -/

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
open AbelianDeformPolarisation (Lie tangentPoint epsilonSection identityStalkAlgebra)
open AbelianDeformGeneratorPackagingSteps
open AbelianDeformTangentCoordinates (coefficientFunctor)
open AbelianDeformTwistHandoff (TwistClosedFibre GeneratorTwistCoordinates)

attribute [local instance] augDerModule

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "CD[" f ";" π ";" K "]" => derivationCech (f ≫ σ[π]) (RingHom.ker π) K
local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local macro "fibreGroup[" G:term ", " L:term ", " h:term "]" : term =>
  `(@CommGrp.mk _ _ _ _ (Over.mk ($G).hom) ($L).grpObjOverMk $h)

theorem exists_closedFibre_generator_cochain_comparison_tangentTranslation_aux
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
          (eC.hom.f 1).hom ξ = x ⊗ₜ[k] w := by
  intro K₀ E eτ
  let _ := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
  obtain ⟨e, he⟩ :=
    AbelianDeformTangentCoordinates.exists_closedFibre_derivationsOn_tensorCoordinates ρ I hI
      (fibreGroup[G, L, hcomm]) p φ hφ hU ε hunit coordinates
  obtain ⟨e', he'⟩ :=
    AbelianDeformTangentCoordinates.exists_closedFibre_derivationsAlongOn_tensorCoordinates ρ I
      hI (fibreGroup[G, L, hcomm]) p φ hφ m hm m₀ hm₀ hU ε hunit coordinates
  obtain ⟨h₁, h₂⟩ := AbelianDeformGeneratorFacesSteps.closedFibreCech_generator_faces ρ I hI
    (fibreGroup[G, L, hcomm]) p φ hφ m hm m₀ hm₀ F hAffine T refinement generator hrefinement
    hgenerator hU ε hunit coordinates e he e' he' τ hτ
  refine ⟨_, _, h₁, h₂, fun x v a w hw ξ hξ => ?_⟩
  have hchart :=
    AbelianDeformTwistNormalizationChartProofs.chartTranslationIdentity I G L hcomm hU ε hunit v
  exact AbelianDeformTwistNormalizationFormulaProofs.derivationCechIso_tangentTranslation_formula ρ I hI G L hcomm p φ hφ hAffine hU ε hunit
    coordinates e he x v a w hw hchart ξ hξ

theorem exists_coefficients_iso_lie_rTensor_tangentPoint_aux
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
                (((tangentPoint G L v).val.appLE U ⊤ hpv).hom b)).snd • a := by
  let := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
  have hone := one_left_eq_one_val G L hcomm
  have hj : (affineOverMap ((Algebra.ofId k k).comp ε) ≫
      affineOpenOver (fibreGroup[G, L, hcomm]).X hU).left = (L.one (𝟙 _)).val := by
    rw [hunit k]
    exact hone
  have hg := one_val_comp_of_tangentPoint G L g D hD
  have hm₀ : (letI := commGroupOfPoints (affineOver k k) (fibreGroup[G, L, hcomm])
      (1 : affineOver k k ⟶ (fibreGroup[G, L, hcomm]).X) ≫
        (Over.homMk g.left (Over.w g) :
          (fibreGroup[G, L, hcomm]).X ⟶ (fibreGroup[G, L, hcomm]).X) = 1) := by
    let := commGroupOfPoints (affineOver k k) (fibreGroup[G, L, hcomm])
    apply Over.OverMorphism.ext
    rw [Over.comp_left]
    change _ ≫ g.left = _
    rw [hone, hg]
  let := identityStalkAlgebra G L
  obtain ⟨θ, hθ⟩ := tangentCoordinates_push G L g hg
  have hDθ : ∀ v, D v = v ∘ₗ θ := by
    intro v
    have h1 : tangentPoint G L (D v) = tangentPush G L g hg (tangentPoint G L v) :=
      TangentPoints.ext (hD v)
    have h2 := congrArg (tangentCoordinates G L k) h1
    change tangentCoordinates G L k ((tangentCoordinates G L k).symm (D v)) =
      tangentCoordinates G L k (tangentPush G L g hg ((tangentCoordinates G L k).symm v)) at h2
    rw [Equiv.apply_symm_apply, hθ, Equiv.apply_symm_apply] at h2
    exact h2
  let : Module Γ((fibreGroup[G, L, hcomm]).X.left, U) (k ⊗[k] I) :=
    Module.compHom _ ((Algebra.ofId k k).comp ε).toRingHom
  rcases subsingleton_or_nontrivial I with hI | hI
  · have : Subsingleton (k ⊗[k] I) := (TensorProduct.lid k I).toEquiv.subsingleton
    have : Subsingleton coordinates.coefficients := ⟨fun v w => by
      have h : coordinates.equiv k (1 ⊗ₜ v) = coordinates.equiv k (1 ⊗ₜ w) :=
        Derivation.ext fun _ => Subsingleton.elim _ _
      exact (TensorProduct.lid k _).symm.injective ((coordinates.equiv k).injective h)⟩
    have : Subsingleton (Lie G L ⊗[k] I) := subsingleton_of_forall_eq 0 fun s => by
      induction s using TensorProduct.inductionOn with
      | tmul l i => rw [Subsingleton.elim i 0, TensorProduct.tmul_zero]
      | add s₁ s₂ h₁ h₂ => rw [h₁, h₂, add_zero]
    exact ⟨(LinearEquiv.ofSubsingleton coordinates.coefficients (Lie G L ⊗[k] I)).toModuleIso,
      fun τ _ => ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _),
      fun _ _ _ => ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩⟩
  · let : Module kᵐᵒᵖ (k ⊗[k] I) := Module.compHom _ (RingEquiv.toOpposite k).symm.toRingHom
    have := isCentralScalar_of_op_eq (k := k) (k ⊗[k] I) (fun _ _ => rfl)
    have := isScalarTower_op_of_central (k := k) (k ⊗[k] I)
    have := isScalarTower_op_of_central (k := k) k
    have hΔ : Module.Finite k (AugDer ((Algebra.ofId k k).comp ε) k) :=
      finite_augDer_of_coordinates ε coordinates
    have hsurj := ((tangentCoordinates G L k).bijective.comp (chartTangent_bijective _
      (affineOpenOver _ hU) ((Algebra.ofId k k).comp ε) hj (hunit k) k)).2
    have hLie : Module.Finite k (Lie G L) := Module.Finite.of_surjective
      (chartCoordinates G L hcomm (affineOpenOver _ hU) ((Algebra.ofId k k).comp ε) hj k) hsurj
    have : Module.Finite k (IsLocalRing.CotangentSpace (G.left.presheaf.stalk
        (((L.one (𝟙 _)).val).base (IsLocalRing.closedPoint k)))) :=
      (_root_.Module.finite_dual_iff (K := k)).mp hLie
    let δ : coordinates.coefficients ≃ₗ[k] AugDer ((Algebra.ofId k k).comp ε) (k ⊗[k] I) :=
      LinearEquiv.ofBijective
        { toFun := fun v => coordinates.equiv k (1 ⊗ₜ v)
          map_add' := fun v w => by rw [TensorProduct.tmul_add, map_add]
          map_smul' := fun c v => Derivation.ext fun x => by
            change coordinates.equiv k (1 ⊗ₜ (c • v)) x = c • coordinates.equiv k (1 ⊗ₜ v) x
            rw [coordinates.equiv_tmul, coordinates.equiv_tmul, map_smul,
              TensorProduct.tmul_smul] }
        ((coordinates.equiv k).bijective.comp (TensorProduct.lid k _).symm.bijective)
    let Ψ := LinearEquiv.ofBijective
      (chartCoordinates G L hcomm (affineOpenOver _ hU) ((Algebra.ofId k k).comp ε) hj
        (k ⊗[k] I))
      ((tangentCoordinates G L _).bijective.comp (chartTangent_bijective _
        (affineOpenOver _ hU) ((Algebra.ofId k k).comp ε) hj (hunit k) (k ⊗[k] I)))
    let Λ := (dualTensorHomEquiv k (IsLocalRing.CotangentSpace (G.left.presheaf.stalk
        (((L.one (𝟙 _)).val).base (IsLocalRing.closedPoint k)))) (k ⊗[k] I)).symm ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl k _) (TensorProduct.lid k I)
    refine ⟨(δ ≪≫ₗ Ψ ≪≫ₗ Λ).toModuleIso, fun τ hτ => ?_, fun v a w => ?_⟩
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v₀
      have h2a := coefficientDifferential_squareZeroPoint (fibreGroup[G, L, hcomm])
        (Over.homMk g.left (Over.w g)) hU ε hunit hm₀ coordinates τ hτ v₀
      have hT : chartTangent _ (affineOpenOver _ hU) _ hj (k ⊗[k] I) (δ (τ.hom v₀)) =
          tangentPush G L g hg
            (chartTangent _ (affineOpenOver _ hU) _ hj (k ⊗[k] I) (δ v₀)) :=
        TangentPoints.ext (congrArg CommaMorphism.left h2a)
      have hstep : Ψ (δ (τ.hom v₀)) = Ψ (δ v₀) ∘ₗ θ := by
        change tangentCoordinates G L _ (chartTangent _ (affineOpenOver _ hU) _ hj (k ⊗[k] I)
          (δ (τ.hom v₀))) = tangentCoordinates G L _ (chartTangent _ (affineOpenOver _ hU) _ hj
            (k ⊗[k] I) (δ v₀)) ∘ₗ θ
        rw [hT, hθ]
      change Λ (Ψ (δ (τ.hom v₀))) = LinearMap.rTensor I D (Λ (Ψ (δ v₀)))
      rw [hstep]
      exact dualTensor_comp θ D hDθ _
    · obtain ⟨dv, hdv⟩ := (chartTangent_bijective _ (affineOpenOver _ hU)
        ((Algebra.ofId k k).comp ε) hj (hunit k) k).2 (tangentPoint G L v)
      have hval : (tangentPoint G L v).val =
          (affineOverMap (squareZeroPoint ((Algebra.ofId k k).comp ε) dv) ≫
            affineOpenOver (fibreGroup[G, L, hcomm]).X hU).left :=
        (congrArg Subtype.val hdv).symm
      obtain ⟨htop, hev⟩ := appLE_chartPoint (fibreGroup[G, L, hcomm]).X hU
        (squareZeroPoint ((Algebra.ofId k k).comp ε) dv) _ hval
      let la : k →ₗ[k] k ⊗[k] I := LinearMap.toSpanSingleton k _ (1 ⊗ₜ a)
      have hΨ : Ψ (compLinDer _ la dv) = la ∘ₗ v := by
        change tangentCoordinates G L _ (chartTangent _ (affineOpenOver _ hU) _ hj (k ⊗[k] I)
          (compLinDer _ la dv)) = la ∘ₗ v
        rw [chartTangent_compLinDer, hdv, tangentCoordinates_map]
        change la ∘ₗ tangentCoordinates G L k ((tangentCoordinates G L k).symm v) = la ∘ₗ v
        rw [Equiv.apply_symm_apply]
      have hΛ : Λ (la ∘ₗ v) = v ⊗ₜ[k] a := by
        apply Λ.symm.injective
        rw [LinearEquiv.symm_apply_apply]
        exact LinearMap.ext fun _ => rfl
      have hc : (δ ≪≫ₗ Ψ ≪≫ₗ Λ) (δ.symm (compLinDer _ la dv)) = v ⊗ₜ[k] a := by
        change Λ (Ψ (δ (δ.symm (compLinDer _ la dv)))) = v ⊗ₜ[k] a
        rw [LinearEquiv.apply_symm_apply, hΨ, hΛ]
      have hδ : ∀ b, δ w b = 1 ⊗ₜ[k] coordinates.evaluate b w := fun b =>
        coordinates.equiv_tmul k 1 w b
      have hla : ∀ b, compLinDer _ la dv b = 1 ⊗ₜ[k] (dv b • a) := fun b => by
        change dv b • (1 ⊗ₜ[k] a : k ⊗[k] I) = _
        rw [← TensorProduct.tmul_smul]
      have hlid : ∀ x y : I, (1 ⊗ₜ[k] x : k ⊗[k] I) = 1 ⊗ₜ[k] y ↔ x = y := fun x y =>
        ⟨fun h => by simpa using congrArg (TensorProduct.lid k I) h, fun h => h ▸ rfl⟩
      have hsnd : ∀ (hpv : ⊤ ≤ (tangentPoint G L v).val ⁻¹ᵁ U) b,
          ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).hom.hom
            (((tangentPoint G L v).val.appLE U ⊤ hpv).hom b)).snd = dv b := fun hpv b => by
        rw [hev hpv b]
        rfl
      change (δ ≪≫ₗ Ψ ≪≫ₗ Λ) w = v ⊗ₜ[k] a ↔ _
      rw [← hc, (δ ≪≫ₗ Ψ ≪≫ₗ Λ).injective.eq_iff, LinearEquiv.eq_symm_apply]
      constructor
      · intro h hpv b
        rw [hsnd hpv b, ← hlid, ← hδ, ← hla, h]
      · intro h
        apply Derivation.ext
        intro b
        rw [hδ, hla, hlid, h htop b, hsnd htop b]

set_option maxHeartbeats 400000 in
theorem exists_generatorTwistCoordinates_translationNormalized_aux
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
          (((structureCech P.fibre P.cover).homologyπ 1).hom x ⊗ₜ[k] v) ⊗ₜ[k] a := by
  have : IsProper P.fibre.hom :=
    MorphismProperty.of_isPullback (P := @IsProper) P.square ‹IsProper f›
  have : GeometricallyIntegral P.fibre.hom :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral) P.square
      ‹GeometricallyIntegral f›
  have : IsProper (Over.mk P.fibre.hom).hom := ‹IsProper P.fibre.hom›
  have : GeometricallyIntegral (Over.mk P.fibre.hom).hom := ‹GeometricallyIntegral P.fibre.hom›
  have hcomm : letI := P.group.grpObjOverMk; IsCommMonObj (Over.mk P.fibre.hom) :=
    letI := P.group.grpObjOverMk
    isCommMonObj_of_isProper_of_geometricallyIntegral (Over.mk P.fibre.hom)
  obtain ⟨U, hU, ε, hunit⟩ :=
    AbelianDeformAffineCoordinatesProofs.exists_affineOpenOver_unit
      (fibreGroup[P.fibre, P.group, hcomm])
  let _ := sectionAlg (fibreGroup[P.fibre, P.group, hcomm]).X.hom U
  have : LocallyOfFiniteType (fibreGroup[P.fibre, P.group, hcomm]).X.hom :=
    inferInstanceAs (LocallyOfFiniteType P.fibre.hom)
  have : Algebra.FiniteType k Γ((fibreGroup[P.fibre, P.group, hcomm]).X.left, U) :=
    ((fibreGroup[P.fibre, P.group, hcomm]).X.hom.finiteType_appLE (isAffineOpen_top _) hU
      le_top).comp
      (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
        (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.surjective)
  obtain ⟨coordinates⟩ :=
    exists_augmentation_derivation_tensorCoordinates (I := RingHom.ker (π : R' →+* R)) ε
  obtain ⟨τ, hτ⟩ :=
    AbelianDeformGeneratorPackagingSteps.exists_isCoefficientDifferential_of_isMonHom
      (fibreGroup[P.fibre, P.group, hcomm]) (Over.homMk P.generator.left (Over.w P.generator))
      (hm₀ := hMon) hU ε hunit coordinates
  have : IsClosedImmersion σ[(π : R' →+* R)] := IsClosedImmersion.spec_of_surjective _ hπ
  have : IsClosedImmersion σ[(ρ : R →+* k)] :=
    IsClosedImmersion.spec_of_surjective _ fun x => ⟨algebraMap k R x, ρ.commutes x⟩
  have : IsClosedImmersion P.reduction :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) P.square.flip inferInstance
  have hsep : IsSeparated P.fibre.hom :=
    MorphismProperty.of_isPullback (P := @IsSeparated) P.square inferInstance
  have : IsSeparated (fibreGroup[P.fibre, P.group, hcomm]).X.hom := hsep
  have : (fibreGroup[P.fibre, P.group, hcomm]).X.left.IsSeparated := by
    constructor
    rw [← terminal.comp_from (fibreGroup[P.fibre, P.group, hcomm]).X.hom]
    infer_instance
  have hAffine : ∀ V : X.Opens, IsAffineOpen V → IsAffineOpen (P.reduction ⁻¹ᵁ V) :=
    fun V hV => hV.preimage P.reduction
  have hcomp : σ[(ρ.comp π : R' →+* k)] = σ[(ρ : R →+* k)] ≫ σ[(π : R' →+* R)] :=
    Spec.map_comp (CommRingCat.ofHom (π : R' →+* R)) (CommRingCat.ofHom (ρ : R →+* k))
  have hφ : IsPullback P.reduction (fibreGroup[P.fibre, P.group, hcomm]).X.hom
      (f ≫ σ[(π : R' →+* R)]) σ[(ρ.comp π : R' →+* k)] := by
    rw [hcomp]
    exact HodgeLean.Foundations.BundleThom.i1_isPullback_postcompose_mono P.square _
  have hm₀ : P.generator.left ≫ P.reduction = P.reduction ≫ j := P.reduces
  let K₀ := AbelianDeformClosedFibreProofs.preimageOrderedAffineCover P.reduction hAffine K
  let F₀ := AbelianDeformClosedFibreProofs.preimageMorphismCover P.reduction P.reduction hm₀
    hAffine hAffine F
  let ref : CechPullback (𝟙 (fibreGroup[P.fibre, P.group, hcomm]).X) K₀ F₀.cover :=
    AbelianDeformCohomology.cechPullbackOfCharts _ K₀ F₀.cover F₀.source.index fun i => by
      change F₀.cover.U i ≤ (𝟙 P.fibre.left) ⁻¹ᵁ K₀.U (F₀.source.index i)
      rw [Scheme.Hom.id_preimage]
      exact F₀.source.le_open i
  let gen : CechPullback
      (Over.homMk P.generator.left (Over.w P.generator) :
        (fibreGroup[P.fibre, P.group, hcomm]).X ⟶ (fibreGroup[P.fibre, P.group, hcomm]).X)
      K₀ F₀.cover :=
    AbelianDeformCohomology.cechPullbackOfCharts _ K₀ F₀.cover F₀.target F₀.le_preimage
  have hEC := exists_closedFibre_generator_cochain_comparison_tangentTranslation_aux (ρ.comp π)
    (RingHom.ker (π : R' →+* R)) hsmall P.fibre P.group hcomm (f ≫ σ[(π : R' →+* R)])
    P.reduction hφ j _ (Over.homMk P.generator.left (Over.w P.generator)) hm₀ F hAffine T
    ref gen rfl rfl hU ε hunit coordinates τ hτ
  have hC := exists_coefficients_iso_lie_rTensor_tangentPoint_aux P.fibre P.group hcomm
    P.generator P.D P.D_on_points hU ε hunit coordinates
  exact exists_generatorTwistCoordinates_of_normalized_pieces π ρ f j hj F T P hcomm
    hAffine ref gen hU ε hunit coordinates τ hτ hEC hC

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformTwistNormalization
