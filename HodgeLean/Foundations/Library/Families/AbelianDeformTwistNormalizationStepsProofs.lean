module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorComparisonSteps
public import HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoffDefs
import all HodgeLean.Foundations.Library.Families.AbelianDeformAffineCoordinatesProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorPackagingStepsProofs
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyVanishingDefs
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCoordinates

/-! Private steps for the proof of the translation normalization of unit 16 (SM.b):
sections of a chart point of an affine open of a group scheme over a field, the degree-one
homology comparison on classes of cycles, and the unit 16 assembly with the twist evaluated on
translation representatives. -/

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
open AbelianDeformGeneratorPackagingSteps
open AbelianDeformTangentCoordinates (coefficientFunctor)
open AbelianDeformTwistHandoff (TwistClosedFibre GeneratorTwistCoordinates)

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "CD[" f ";" π ";" K "]" => derivationCech (f ≫ σ[π]) (RingHom.ker π) K
local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local macro "fibreGroup[" G:term ", " L:term ", " h:term "]" : term =>
  `(@CommGrp.mk _ _ _ _ (Over.mk ($G).hom) ($L).grpObjOverMk $h)

/-- A point of an affine open `U` given by an algebra map `g` out of the sections over `U`
lands in `U`, and on sections over `U` it is `g`, read through `ΓSpecIso`. -/
private theorem appLE_chartPoint {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (X : Over (Spec (CommRingCat.of k))) {U : X.left.Opens} (hU : IsAffineOpen U)
    (g : letI := sectionAlg X.hom U; Γ(X.left, U) →ₐ[k] R)
    (P : Spec (CommRingCat.of R) ⟶ X.left)
    (hP : P = (letI := sectionAlg X.hom U; (affineOverMap g ≫ affineOpenOver X hU).left)) :
    ⊤ ≤ P ⁻¹ᵁ U ∧ ∀ (hpv : ⊤ ≤ P ⁻¹ᵁ U) (b : Γ(X.left, U)),
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom ((P.appLE U ⊤ hpv).hom b) = g b := by
  let := sectionAlg X.hom U
  have hP' : P = Spec.map (CommRingCat.ofHom g.toRingHom) ≫ hU.fromSpec := hP
  clear hP
  subst hP'
  have h1 : (⊤ : (Spec Γ(X.left, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U := hU.fromSpec_preimage_self.ge
  have h2 : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤
      Spec.map (CommRingCat.ofHom g.toRingHom) ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have htop : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤
      (Spec.map (CommRingCat.ofHom g.toRingHom) ≫ hU.fromSpec) ⁻¹ᵁ U :=
    fun x _ => h1 (show (Spec.map (CommRingCat.ofHom g.toRingHom)).base x ∈
      (⊤ : (Spec Γ(X.left, U)).Opens) from trivial)
  refine ⟨htop, fun hpv b => ?_⟩
  have hfrom : hU.fromSpec.appLE U ⊤ h1 = (Scheme.ΓSpecIso Γ(X.left, U)).inv := by
    rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    have : (eqToHom hU.fromSpec_preimage_self).op ≫ (homOfLE h1).op =
        𝟙 (Opposite.op (⊤ : (Spec Γ(X.left, U)).Opens)) := Subsingleton.elim _ _
    rw [this, CategoryTheory.Functor.map_id, Category.comp_id]
  have hspec : (Spec.map (CommRingCat.ofHom g.toRingHom)).appLE ⊤ ⊤ h2 =
      (Spec.map (CommRingCat.ofHom g.toRingHom)).appTop :=
    Scheme.Hom.appLE_eq_app _
  have hcomp : (Spec.map (CommRingCat.ofHom g.toRingHom) ≫ hU.fromSpec).appLE U ⊤ hpv =
      hU.fromSpec.appLE U ⊤ h1 ≫ (Spec.map (CommRingCat.ofHom g.toRingHom)).appLE ⊤ ⊤ h2 :=
    (Scheme.Hom.appLE_comp_appLE _ _ U ⊤ ⊤ h1 h2).symm
  have key : (Spec.map (CommRingCat.ofHom g.toRingHom) ≫ hU.fromSpec).appLE U ⊤ hpv ≫
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom = CommRingCat.ofHom g.toRingHom := by
    rw [hcomp, hfrom, hspec, Category.assoc, Scheme.ΓSpecIso_naturality]
    exact Iso.inv_hom_id_assoc (Scheme.ΓSpecIso Γ(X.left, U)) _
  exact congrArg (fun f => f.hom b) key

/-- `ShortComplex.mapHomologyIso` on classes of cycles: it is `F` applied to the class map,
after `ShortComplex.mapCyclesIso`. -/
private theorem homologyπ_mapHomologyIso_hom {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (S : ShortComplex C) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [S.HasHomology] [(S.map F).HasHomology]
    [F.PreservesLeftHomologyOf S] :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  rw [ShortComplex.LeftHomologyData.mapHomologyIso_eq S.leftHomologyData F,
    ShortComplex.LeftHomologyData.mapCyclesIso_eq S.leftHomologyData F]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc]
  congr 1
  rw [ShortComplex.LeftHomologyData.map_π, ← F.map_comp, ← F.map_comp,
    ShortComplex.LeftHomologyData.π_comp_homologyIso_inv]

/-- `homology_coefficient_comparison` (`AbelianDeformGeneratorPackagingStepsProofs`) with the
value of `α` on the class of a cycle whose image under `eC` is a pure tensor `x₀ ⊗ w`: it is
`[x₀] ⊗ w`. -/
private theorem homology_coefficient_comparison_tmul
    {k S : Type u} [Field k] [CommRing S] (ρ : S →+* k) (V : ModuleCat.{u} k) (τ : V ⟶ V)
    {C₀ D₀ : CochainComplex (ModuleCat.{u} k) ℕ} (refinement generator : C₀ ⟶ D₀)
    {C D : CochainComplex (ModuleCat.{u} S) ℕ} (source target : C ⟶ D) :
    let E := (AbelianDeformTangentCoordinates.coefficientFunctor ρ V).mapHomologicalComplex
      (ComplexShape.up ℕ)
    let eτ := (NatTrans.mapHomologicalComplex
      (Functor.whiskerRight ((MonoidalCategory.tensoringRight (ModuleCat.{u} k)).map τ)
        (ModuleCat.restrictScalars ρ)) (ComplexShape.up ℕ)).app D₀
    ∀ (eC : C ≅ E.obj C₀) (eD : D ≅ E.obj D₀),
      source ≫ eD.hom = eC.hom ≫ (E.map refinement ≫ eτ) →
      target ≫ eD.hom = eC.hom ≫ E.map generator →
      ∃ (α : C.homology 1 ≃+ C₀.homology 1 ⊗[k] V) (β : D.homology 1 ≃+ D₀.homology 1 ⊗[k] V),
        (∀ x, β ((HomologicalComplex.homologyMap source 1).hom x) =
          TensorProduct.map (HomologicalComplex.homologyMap refinement 1).hom τ.hom (α x)) ∧
        (∀ x, β ((HomologicalComplex.homologyMap target 1).hom x) =
          TensorProduct.map (HomologicalComplex.homologyMap generator 1).hom LinearMap.id
            (α x)) ∧
        ∀ (ξ : C.cycles 1) (x₀ : C₀.cycles 1) (w : V),
          (eC.hom.f 1).hom ((C.iCycles 1).hom ξ) = (C₀.iCycles 1).hom x₀ ⊗ₜ[k] w →
          α ((C.homologyπ 1).hom ξ) = (C₀.homologyπ 1).hom x₀ ⊗ₜ[k] w := by
  intro E eτ eC eD hsource htarget
  let F := AbelianDeformTangentCoordinates.coefficientFunctor ρ V
  let H := HomologicalComplex.homologyFunctor (ModuleCat S) (ComplexShape.up ℕ) 1
  let H₀ := HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) 1
  have : PreservesFiniteColimits (MonoidalCategory.tensorRight V) :=
    preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight V)
  have : PreservesFiniteColimits F := comp_preservesFiniteColimits
    (MonoidalCategory.tensorRight V) (ModuleCat.restrictScalars ρ)
  have : F.PreservesHomology := Functor.preservesHomologyOfExact F
  let aC : H.obj (E.obj C₀) ≅ F.obj (H₀.obj C₀) := (C₀.sc 1).mapHomologyIso F
  let aD : H.obj (E.obj D₀) ≅ F.obj (H₀.obj D₀) := (D₀.sc 1).mapHomologyIso F
  have naturality (g : C₀ ⟶ D₀) :
      H.map (E.map g) ≫ aD.hom = aC.hom ≫ F.map (H₀.map g) :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.up ℕ) 1).map g) F
  let twistNat : F ⟶ F := Functor.whiskerRight
    ((MonoidalCategory.tensoringRight (ModuleCat.{u} k)).map τ) (ModuleCat.restrictScalars ρ)
  have htwistNat : H.map eτ ≫ aD.hom = aD.hom ≫ twistNat.app (H₀.obj D₀) := by
    have h : ShortComplex.homologyMap ((D₀.sc 1).mapNatTrans twistNat) =
        aD.hom ≫ twistNat.app (H₀.obj D₀) ≫ aD.inv :=
      ShortComplex.homologyMap_mapNatTrans (D₀.sc 1) twistNat
    change ShortComplex.homologyMap ((D₀.sc 1).mapNatTrans twistNat) ≫ aD.hom = _
    rw [h]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let bC := H.mapIso eC ≪≫ aC
  let bD := H.mapIso eD ≪≫ aD
  have hs : H.map source ≫ bD.hom =
      bC.hom ≫ F.map (H₀.map refinement) ≫ twistNat.app (H₀.obj D₀) := by
    change H.map source ≫ (H.map eD.hom ≫ aD.hom) =
      (H.map eC.hom ≫ aC.hom) ≫ F.map (H₀.map refinement) ≫ twistNat.app (H₀.obj D₀)
    rw [← Category.assoc, ← H.map_comp, hsource, H.map_comp, H.map_comp]
    simp only [Category.assoc]
    rw [htwistNat, ← Category.assoc (H.map (E.map refinement)), naturality]
    simp only [Category.assoc]
  have ht : H.map target ≫ bD.hom = bC.hom ≫ F.map (H₀.map generator) := by
    change H.map target ≫ (H.map eD.hom ≫ aD.hom) =
      (H.map eC.hom ≫ aC.hom) ≫ F.map (H₀.map generator)
    rw [← Category.assoc, ← H.map_comp, htarget, H.map_comp, Category.assoc, naturality,
      Category.assoc]
  refine ⟨bC.toLinearEquiv.toAddEquiv, bD.toLinearEquiv.toAddEquiv, fun x => ?_, fun x => ?_,
    fun ξ x₀ w hξ => ?_⟩
  · refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hs) x).trans ?_
    change (LinearMap.lTensor _ τ.hom)
        ((LinearMap.rTensor _ (HomologicalComplex.homologyMap refinement 1).hom) (bC.hom.hom x)) =
      TensorProduct.map (HomologicalComplex.homologyMap refinement 1).hom τ.hom (bC.hom.hom x)
    exact LinearMap.congr_fun (LinearMap.lTensor_comp_rTensor ..) _
  · exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ht) x
  · let z := (HomologicalComplex.cyclesMap eC.hom 1).hom ξ
    have h1 : (H.map eC.hom).hom ((C.homologyπ 1).hom ξ) = ((E.obj C₀).homologyπ 1).hom z :=
      congrArg (fun g => g.hom ξ) (HomologicalComplex.homologyπ_naturality eC.hom 1)
    have h2 : aC.hom.hom (((E.obj C₀).homologyπ 1).hom z) =
        (F.map (C₀.sc 1).homologyπ).hom (((C₀.sc 1).mapCyclesIso F).hom.hom z) :=
      congrArg (fun g => g.hom z) (homologyπ_mapHomologyIso_hom (C₀.sc 1) F)
    have hinj : Function.Injective (LinearMap.rTensor V (C₀.sc 1).iCycles.hom) :=
      Module.Flat.rTensor_preserves_injective_linearMap _
        ((ModuleCat.mono_iff_injective _).1 inferInstance)
    have h3 : ((C₀.sc 1).mapCyclesIso F).hom.hom z = x₀ ⊗ₜ[k] w := by
      apply hinj
      rw [LinearMap.rTensor_tmul]
      have e1 := congrArg (fun g => g.hom z) (ShortComplex.mapCyclesIso_hom_iCycles (C₀.sc 1) F)
      have e2 := congrArg (fun g => g.hom ξ) (HomologicalComplex.cyclesMap_i eC.hom 1)
      exact e1.trans (e2.trans hξ)
    change aC.hom.hom ((H.map eC.hom).hom ((C.homologyπ 1).hom ξ)) = _
    rw [h1, h2, h3]
    rfl

/-- `exists_tensor_addEquiv_of_module_eq` (`AbelianDeformGeneratorPackagingStepsProofs`) with
the identification on pure tensors. -/
private theorem exists_tensor_addEquiv_of_module_eq_tmul {k N J : Type u} [CommSemiring k]
    [AddCommGroup N] [Module k N] [AddCommGroup J] (i₁ i₂ : Module k J) (h : i₁ = i₂) :
    ∃ e : (letI := i₁; N ⊗[k] J) ≃+ (letI := i₂; N ⊗[k] J),
      (∀ (f : N →ₗ[k] N) (z : letI := i₁; N ⊗[k] J),
        e ((letI := i₁; TensorProduct.map f (LinearMap.id (R := k) (M := J))) z) =
          (letI := i₂; TensorProduct.map f (LinearMap.id (R := k) (M := J))) (e z)) ∧
      ∀ (n : N) (y : J), e (letI := i₁; n ⊗ₜ[k] y) = (letI := i₂; n ⊗ₜ[k] y) := by
  subst h
  exact ⟨AddEquiv.refl _, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The identity of a scheme on sections between two opens is the restriction map. -/
private theorem id_appLE_eq_map {Y : Scheme.{u}} (U V : Y.Opens) (e : V ≤ (𝟙 Y) ⁻¹ᵁ U) :
    Scheme.Hom.appLE (𝟙 Y) U V e = Y.presheaf.map (homOfLE e).op := by
  rw [Scheme.Hom.appLE, Scheme.Hom.id_app]
  exact Category.id_comp _

set_option maxHeartbeats 400000 in
/-- The unit 16 assembly of piece 16d
(`nonempty_generatorTwistCoordinates_of_isCoefficientDifferential_aux`) on the outputs of
`exists_closedFibre_generator_cochain_comparison_tangentTranslation` and
`exists_coefficients_iso_lie_rTensor_tangentPoint`, with `Q.twist` evaluated on the translation
representatives (the step `hpack` of
`exists_generatorTwistCoordinates_translationNormalized_of_suppliers_check`). -/
private theorem exists_generatorTwistCoordinates_of_normalized_pieces
    {k R' R : Type u} [Field k] [CommRing R'] [CommRing R] [Algebra k R'] [Algebra k R]
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsSeparated f]
    (j : X ⟶ X) (hj : j ≫ f = f)
    {K : X.OrderedAffineCover} (F : MorphismCover j K K)
    (T : ComparisonMaps j
      ((Category.assoc j f σ[(π : R' →+* R)]).symm.trans
        (congrArg (· ≫ σ[(π : R' →+* R)]) hj)) (RingHom.ker (π : R' →+* R)) F)
    (P : TwistClosedFibre (ρ : R →+* k) f j K) :
    ∀ (hcomm : letI := P.group.grpObjOverMk; IsCommMonObj (Over.mk P.fibre.hom))
        [(fibreGroup[P.fibre, P.group, hcomm]).X.left.IsSeparated]
        (hAffine : ∀ V : X.Opens, IsAffineOpen V → IsAffineOpen (P.reduction ⁻¹ᵁ V))
        (refinement : CechPullback (𝟙 (fibreGroup[P.fibre, P.group, hcomm]).X)
          (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover P.reduction hAffine K)
          (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover P.reduction hAffine F.cover))
        (generator : CechPullback (Over.homMk P.generator.left (Over.w P.generator) :
            (fibreGroup[P.fibre, P.group, hcomm]).X ⟶ (fibreGroup[P.fibre, P.group, hcomm]).X)
          (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover P.reduction hAffine K)
          (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover P.reduction hAffine F.cover))
        {U : (fibreGroup[P.fibre, P.group, hcomm]).X.left.Opens} (hU : IsAffineOpen U)
        (ε : letI := sectionAlg (fibreGroup[P.fibre, P.group, hcomm]).X.hom U
          Γ((fibreGroup[P.fibre, P.group, hcomm]).X.left, U) →ₐ[k] k)
        (hunit : letI := sectionAlg (fibreGroup[P.fibre, P.group, hcomm]).X.hom U
          ∀ (A : Type u) [CommRing A] [Algebra k A],
            letI := commGroupOfPoints (affineOver k A) (fibreGroup[P.fibre, P.group, hcomm])
            affineOverMap ((Algebra.ofId k A).comp ε) ≫
              affineOpenOver (fibreGroup[P.fibre, P.group, hcomm]).X hU = 1)
        (coordinates : letI := sectionAlg (fibreGroup[P.fibre, P.group, hcomm]).X.hom U
          AugmentationDerivationCoordinates (I := RingHom.ker (π : R' →+* R)) ε)
        (τ : letI := sectionAlg (fibreGroup[P.fibre, P.group, hcomm]).X.hom U
          coordinates.coefficients ⟶ coordinates.coefficients)
        (_hτ : IsCoefficientDifferential (fibreGroup[P.fibre, P.group, hcomm])
          (Over.homMk P.generator.left (Over.w P.generator)) hU ε hunit coordinates τ),
        (letI := sectionAlg (fibreGroup[P.fibre, P.group, hcomm]).X.hom U
            let K₀ := AbelianDeformClosedFibreProofs.preimageOrderedAffineCover P.reduction hAffine K
            let E := (coefficientFunctor ((ρ.comp π : R' →ₐ[k] k) : R' →+* k) coordinates.coefficients).mapHomologicalComplex
              (ComplexShape.up ℕ)
            let eτ := (NatTrans.mapHomologicalComplex
              (Functor.whiskerRight ((MonoidalCategory.tensoringRight (ModuleCat.{u} k)).map τ)
                (ModuleCat.restrictScalars ((ρ.comp π : R' →ₐ[k] k) : R' →+* k))) (ComplexShape.up ℕ)).app
              (structureCech (fibreGroup[P.fibre, P.group, hcomm]).X
                (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover P.reduction hAffine F.cover))
            ∃ (eC : derivationCech (f ≫ σ[(π : R' →+* R)]) (RingHom.ker (π : R' →+* R)) K ≅ E.obj (structureCech (fibreGroup[P.fibre, P.group, hcomm]).X K₀))
              (eD : morphismCech (p := f ≫ σ[(π : R' →+* R)])
                (q := f ≫ σ[(π : R' →+* R)]) j (RingHom.ker (π : R' →+* R)) F ≅ E.obj (structureCech
                (fibreGroup[P.fibre, P.group, hcomm]).X
                (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover P.reduction hAffine F.cover))),
              T.source ≫ eD.hom = eC.hom ≫ (E.map refinement.cochain ≫ eτ) ∧
              T.target ≫ eD.hom = eC.hom ≫ E.map generator.cochain ∧
              ∀ (x : (structureCech (fibreGroup[P.fibre, P.group, hcomm]).X K₀).X 1) (v : Lie P.fibre P.group) (a : RingHom.ker (π : R' →+* R))
                (w : coordinates.coefficients),
                (∀ (hpv : ⊤ ≤ (tangentPoint P.fibre P.group v).val ⁻¹ᵁ U)
                    (b : Γ((fibreGroup[P.fibre, P.group, hcomm]).X.left, U)),
                  coordinates.evaluate b w =
                    ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).hom.hom
                      (((tangentPoint P.fibre P.group v).val.appLE U ⊤ hpv).hom b)).snd • a) →
                ∀ ξ : (derivationCech (f ≫ σ[(π : R' →+* R)]) (RingHom.ker (π : R' →+* R)) K).X 1,
                  (∀ (s : Fin 2 → K.ι)
                      (W : {W : X.Opens // W ≤ inter K.U s ∧ IsAffineOpen W})
                      (hW : P.reduction ⁻¹ᵁ W.val ≤ inter K₀.U s)
                      (h y : Γ(X, W.val)) (d : Γ((fibreGroup[P.fibre, P.group, hcomm]).X.left, P.reduction ⁻¹ᵁ W.val))
                      (hopen : pullback.fst P.fibre.hom (SquareZero.toBase k k) ⁻¹ᵁ (P.reduction ⁻¹ᵁ W.val) ≤
                        P.group.mulRight (SquareZero.toBase k k)
                          ⟨(tangentPoint P.fibre P.group v).val, (tangentPoint P.fibre P.group v).property.1⟩ ⁻¹ᵁ
                            (P.reduction ⁻¹ᵁ W.val)),
                      (let pv := tangentPoint P.fibre P.group v
                        let proj := pullback.fst P.fibre.hom (SquareZero.toBase k k)
                        let tr := P.group.mulRight (SquareZero.toBase k k) ⟨pv.val, pv.property.1⟩
                        let U₀ := P.reduction ⁻¹ᵁ W.val
                        (tr.appLE U₀ (proj ⁻¹ᵁ U₀) hopen).hom ((P.reduction.app W.val).hom h) =
                          (proj.app U₀).hom ((P.reduction.app W.val).hom h) +
                            epsilonSection P.fibre (proj ⁻¹ᵁ U₀) * (proj.app U₀).hom d) →
                      (P.reduction.app W.val).hom y =
                        ((fibreGroup[P.fibre, P.group, hcomm]).X.left.presheaf.map (homOfLE hW).op).hom
                          ((cechπ K₀.U (structureSections (fibreGroup[P.fibre, P.group, hcomm]).X) 1 s).hom x) * d →
                      letI := sectionAlg (f ≫ σ[(π : R' →+* R)]) W.val
                      ((cechπ K.U (derivationPresheaf (f ≫ σ[(π : R' →+* R)])
                        (RingHom.ker (π : R' →+* R))) 1 s).hom ξ).val W h = y ⊗ₜ[R'] a) →
                  (eC.hom.f 1).hom ξ = x ⊗ₜ[k] w) →
        (letI := sectionAlg (fibreGroup[P.fibre, P.group, hcomm]).X.hom U
            ∃ c : coordinates.coefficients ≅ ModuleCat.of k (Lie P.fibre P.group ⊗[k] RingHom.ker (π : R' →+* R)),
              (∀ τ : coordinates.coefficients ⟶ coordinates.coefficients,
                IsCoefficientDifferential (fibreGroup[P.fibre, P.group, hcomm]) (Over.homMk P.generator.left (Over.w P.generator))
                  hU ε hunit coordinates τ →
                τ ≫ c.hom = c.hom ≫ ModuleCat.ofHom (LinearMap.rTensor (RingHom.ker (π : R' →+* R)) P.D)) ∧
              ∀ (v : Lie P.fibre P.group) (a : RingHom.ker (π : R' →+* R)) (w : coordinates.coefficients),
                c.hom.hom w = v ⊗ₜ[k] a ↔
                  ∀ (hpv : ⊤ ≤ (tangentPoint P.fibre P.group v).val ⁻¹ᵁ U)
                    (b : Γ((fibreGroup[P.fibre, P.group, hcomm]).X.left, U)),
                    coordinates.evaluate b w =
                      ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).hom.hom
                        (((tangentPoint P.fibre P.group v).val.appLE U ⊤ hpv).hom b)).snd • a) →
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
  intro hcomm _ hAffine ref gen U hU ε hunit coordinates τ hτ hEC hC
  let _ := sectionAlg (fibreGroup[P.fibre, P.group, hcomm]).X.hom U
  have hsep : IsSeparated P.fibre.hom :=
    MorphismProperty.of_isPullback (P := @IsSeparated) P.square inferInstance
  have : IsSeparated (fibreGroup[P.fibre, P.group, hcomm]).X.hom := hsep
  let K₀ := AbelianDeformClosedFibreProofs.preimageOrderedAffineCover P.reduction hAffine K
  let incl : CechPullback (𝟙 (fibreGroup[P.fibre, P.group, hcomm]).X) P.cover K₀ :=
    AbelianDeformCohomology.cechPullbackOfCharts _ P.cover K₀ P.index.symm fun i =>
      ((P.preimage _).trans (congrArg (fun c => P.reduction ⁻¹ᵁ K.U c)
        (P.index.apply_symm_apply i))).symm.le
  obtain ⟨eC, eD, hsource, htarget, hformula⟩ := hEC
  obtain ⟨c, hcτ, hcv⟩ := hC
  have hc := hcτ τ hτ
  -- degree-one homology of the coefficient complexes, with the value on classes
  obtain ⟨α, β, hαs, hαt, hαx⟩ := homology_coefficient_comparison_tmul
    ((ρ.comp π : R' →ₐ[k] k) : R' →+* k) coordinates.coefficients τ ref.cochain gen.cochain
    T.source T.target eC eD hsource htarget
  -- the refinement identifications and the generator operator `P.U` (as in the 16d assembly)
  let eA := LinearEquiv.ofBijective (incl.onH 1)
    (AbelianDeformCohomology.structureCech_affineRefinement_bijective _ incl 1 one_pos)
  let eB := LinearEquiv.ofBijective (ref.onH 1)
    (AbelianDeformCohomology.structureCech_affineRefinement_bijective _ ref 1 one_pos)
  have hB : ∀ w, gen.onH 1 (incl.onH 1 w) = ref.onH 1 (incl.onH 1 (P.U w)) :=
    onH_generator_eq_refinement_onH (X := (fibreGroup[P.fibre, P.group, hcomm]).X)
      P.pullIdentity P.pullGenerator P.U P.U_on_refinement incl ref gen
  obtain ⟨e₃, he₃, he₃t⟩ := exists_tensor_addEquiv_of_module_eq_tmul
    (N := (structureCech P.fibre P.cover).homology 1 ⊗[k] Lie P.fibre P.group)
    (J := RingHom.ker (π : R' →+* R)) inferInstance (Module.compHom _ (algebraMap k R'))
    (ideal_module_compHom_algebraMap_eq_aux (k := k) (RingHom.ker (π : R' →+* R))).symm
  let ψ₁ := (TensorProduct.congr eA.symm c.toLinearEquiv).trans
    (TensorProduct.assoc k ((structureCech P.fibre P.cover).homology 1)
      (Lie P.fibre P.group) (RingHom.ker (π : R' →+* R))).symm
  let ψ₂ := (TensorProduct.congr (eA.trans eB).symm c.toLinearEquiv).trans
    (TensorProduct.assoc k ((structureCech P.fibre P.cover).homology 1)
      (Lie P.fibre P.group) (RingHom.ker (π : R' →+* R))).symm
  have keyU : ∀ (h : (structureCech P.fibre P.cover).homology 1)
      (s : Lie P.fibre P.group ⊗[k] RingHom.ker (π : R' →+* R)),
      (TensorProduct.assoc k ((structureCech P.fibre P.cover).homology 1)
        (Lie P.fibre P.group) (RingHom.ker (π : R' →+* R))).symm (P.U h ⊗ₜ[k] s) =
        TensorProduct.map (TensorProduct.map P.U LinearMap.id) LinearMap.id
          ((TensorProduct.assoc k ((structureCech P.fibre P.cover).homology 1)
            (Lie P.fibre P.group) (RingHom.ker (π : R' →+* R))).symm (h ⊗ₜ[k] s)) := by
    intro h s
    induction s using TensorProduct.inductionOn with
    | tmul l x =>
      simp only [TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
    | add s s' hs hs' => simp only [TensorProduct.tmul_add, map_add, hs, hs']
  have keyD : ∀ (h : (structureCech P.fibre P.cover).homology 1)
      (s : Lie P.fibre P.group ⊗[k] RingHom.ker (π : R' →+* R)),
      (TensorProduct.assoc k ((structureCech P.fibre P.cover).homology 1)
        (Lie P.fibre P.group) (RingHom.ker (π : R' →+* R))).symm
          (h ⊗ₜ[k] LinearMap.rTensor (RingHom.ker (π : R' →+* R)) P.D s) =
        TensorProduct.map (TensorProduct.map LinearMap.id P.D) LinearMap.id
          ((TensorProduct.assoc k ((structureCech P.fibre P.cover).homology 1)
            (Lie P.fibre P.group) (RingHom.ker (π : R' →+* R))).symm (h ⊗ₜ[k] s)) := by
    intro h s
    induction s using TensorProduct.inductionOn with
    | tmul l x =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul,
        LinearMap.id_apply]
    | add s s' hs hs' => simp only [map_add, TensorProduct.tmul_add, hs, hs']
  have hct : ∀ t, c.toLinearEquiv (τ.hom t) =
      LinearMap.rTensor (RingHom.ker (π : R' →+* R)) P.D (c.toLinearEquiv t) :=
    fun t => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hc) t
  have mainT : ∀ y, ψ₂ (TensorProduct.map (HomologicalComplex.homologyMap gen.cochain 1).hom
      LinearMap.id y) = TensorProduct.map (TensorProduct.map P.U LinearMap.id) LinearMap.id
        (ψ₁ y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul v t =>
      have hv : (eA.trans eB).symm ((HomologicalComplex.homologyMap gen.cochain 1).hom v) =
          P.U (eA.symm v) := by
        rw [LinearEquiv.symm_apply_eq]
        have h := hB (eA.symm v)
        rw [show incl.onH 1 (eA.symm v) = v from eA.apply_symm_apply v] at h
        exact h
      simp only [ψ₁, ψ₂, TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.trans_apply,
        TensorProduct.congr_tmul, hv]
      exact keyU (eA.symm v) (c.toLinearEquiv t)
    | add y y' hy hy' => simp only [map_add, hy, hy']
  have mainS : ∀ y, ψ₂ (TensorProduct.map (HomologicalComplex.homologyMap ref.cochain 1).hom
      τ.hom y) = TensorProduct.map (TensorProduct.map LinearMap.id P.D) LinearMap.id
        (ψ₁ y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul v t =>
      have hv : (eA.trans eB).symm ((HomologicalComplex.homologyMap ref.cochain 1).hom v) =
          eA.symm v := by
        rw [LinearEquiv.symm_apply_eq]
        exact (congrArg (ref.onH 1) (eA.apply_symm_apply v)).symm
      simp only [ψ₁, ψ₂, TensorProduct.map_tmul, LinearEquiv.trans_apply,
        TensorProduct.congr_tmul, hv, hct]
      exact keyD (eA.symm v) (c.toLinearEquiv t)
    | add y y' hy hy' => simp only [map_add, hy, hy']
  refine ⟨{
    twist := (α.trans (ψ₁.toAddEquiv.trans e₃)).toIntLinearEquiv
    comparison := (β.trans (ψ₂.toAddEquiv.trans e₃)).toIntLinearEquiv
    target_commutes := fun ξ => ?_
    source_commutes := fun ξ => ?_ }, fun x v a ξ hξ => ?_⟩
  · refine (congrArg e₃ (?_ : ψ₂ (β _) = TensorProduct.map (TensorProduct.map P.U LinearMap.id)
      LinearMap.id (ψ₁ (α _)))).trans (he₃ (TensorProduct.map P.U LinearMap.id) _)
    exact (congrArg ψ₂ (hαt _)).trans (mainT _)
  · refine (congrArg e₃ (?_ : ψ₂ (β _) = TensorProduct.map (TensorProduct.map LinearMap.id P.D)
      LinearMap.id (ψ₁ (α _)))).trans (he₃ (TensorProduct.map LinearMap.id P.D) _)
    exact (congrArg ψ₂ (hαs _)).trans (mainS _)
  -- the normalization on representatives: `w := c⁻¹ (v ⊗ a)` and `x₀` the refined cycle
  let w := c.inv.hom (v ⊗ₜ[k] a)
  have hw : c.hom.hom w = v ⊗ₜ[k] a := by
    change (c.inv ≫ c.hom).hom (v ⊗ₜ[k] a) = _
    rw [c.inv_hom_id]
    rfl
  let x₀ := (HomologicalComplex.cyclesMap incl.cochain 1).hom x
  have hx₀ : ((structureCech (fibreGroup[P.fibre, P.group, hcomm]).X K₀).iCycles 1).hom x₀ =
      (incl.cochain.f 1).hom (((structureCech P.fibre P.cover).iCycles 1).hom x) :=
    congrArg (fun g => g.hom x) (HomologicalComplex.cyclesMap_i incl.cochain 1)
  have heC : (eC.hom.f 1).hom ((CD[f; (π : R' →+* R); K].iCycles 1).hom ξ) =
      ((structureCech (fibreGroup[P.fibre, P.group, hcomm]).X K₀).iCycles 1).hom x₀ ⊗ₜ[k] w := by
    rw [hx₀]
    refine hformula _ v a w ((hcv v a w).1 hw) _ ?_
    intro s W hW h y d hopen htr hy
    obtain ⟨t, rfl⟩ : ∃ t, s = P.index ∘ t :=
      ⟨P.index.symm ∘ s, funext fun i => (P.index.apply_symm_apply (s i)).symm⟩
    have ht : incl.chart ∘ (P.index ∘ t) = t := funext fun i => P.index.symm_apply_apply (t i)
    have hW' : P.reduction ⁻¹ᵁ W.val ≤ inter P.cover.U t := by
      refine hW.trans ((incl.tupleMapsTo 1 (P.index ∘ t)).trans ?_)
      rw [ht]
      change (𝟙 P.fibre.left) ⁻¹ᵁ inter P.cover.U t ≤ inter P.cover.U t
      rw [Scheme.Hom.id_preimage]
    refine hξ t W hW' h y d hopen htr (hy.trans ?_)
    congr 1
    refine (congrArg (P.fibre.left.presheaf.map (homOfLE hW).op).hom
      (incl.component_apply 1 (P.index ∘ t)
        (((structureCech P.fibre P.cover).iCycles 1).hom x))).trans ?_
    have key : ∀ (t' : Fin 2 → P.cover.ι), t' = t →
        ∀ e : P.reduction ⁻¹ᵁ W.val ≤ (𝟙 P.fibre.left) ⁻¹ᵁ inter P.cover.U t',
        ((Scheme.Hom.appLE (𝟙 P.fibre.left) (inter P.cover.U t')
            (P.reduction ⁻¹ᵁ W.val) e).hom
            ((cechπ P.cover.U (structureSections P.fibre) 1 t').hom
              (((structureCech P.fibre P.cover).iCycles 1).hom x))) =
          (P.fibre.left.presheaf.map (homOfLE hW').op).hom
            ((cechπ P.cover.U (structureSections P.fibre) 1 t).hom
              (((structureCech P.fibre P.cover).iCycles 1).hom x)) := by
      intro t' ht' e
      subst t'
      rw [id_appLE_eq_map]
      rfl
    exact (congrArg (fun g => g.hom ((cechπ P.cover.U (structureSections P.fibre) 1
        (incl.chart ∘ (P.index ∘ t))).hom (((structureCech P.fibre P.cover).iCycles 1).hom x)))
      (Scheme.Hom.appLE_map (𝟙 P.fibre.left)
        (incl.tupleMapsTo 1 (P.index ∘ t)) (homOfLE hW).op)).trans (key _ ht _)
  have ha : eA.symm (((structureCech (fibreGroup[P.fibre, P.group, hcomm]).X K₀).homologyπ 1).hom
      x₀) = ((structureCech P.fibre P.cover).homologyπ 1).hom x := by
    rw [LinearEquiv.symm_apply_eq]
    exact (congrArg (fun g => g.hom x) (HomologicalComplex.homologyπ_naturality incl.cochain 1)).symm
  have hcw : c.toLinearEquiv w = v ⊗ₜ[k] a := hw
  change e₃ (ψ₁ (α ((CD[f; (π : R' →+* R); K].homologyπ 1).hom ξ))) = _
  rw [hαx ξ x₀ w heC]
  simp only [ψ₁, LinearEquiv.trans_apply, TensorProduct.congr_tmul, hcw,
    TensorProduct.assoc_symm_tmul]
  exact (congrArg (fun z => e₃ ((z ⊗ₜ[k] v) ⊗ₜ[k] a)) ha).trans (he₃t _ _)

namespace AbelianDeformTwistNormalizationStepsProofs

/-- The binder `hpv` of the tangent-point formulas always holds: if the unit of the closed fibre
factors through the affine chart `U` (hypothesis `hunit`), then the dual-number point
`tangentPoint G L v` lands in `U`. Used by `AbelianDeformTwistNormalizationFillChecks`. -/
theorem top_le_tangentPoint_preimage {k : Type u} [Field k]
    (G : Over (Spec (CommRingCat.of k))) (L : RelativeGroupLaw k G.hom)
    (hcomm : letI := L.grpObjOverMk; IsCommMonObj (Over.mk G.hom))
    {U : (fibreGroup[G, L, hcomm]).X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
      Γ((fibreGroup[G, L, hcomm]).X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) (fibreGroup[G, L, hcomm])
        affineOverMap ((Algebra.ofId k A).comp ε) ≫
          affineOpenOver (fibreGroup[G, L, hcomm]).X hU = 1)
    (v : Lie G L) :
    ⊤ ≤ (tangentPoint G L v).val ⁻¹ᵁ U := by
  let := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
  have hj : (affineOverMap ((Algebra.ofId k k).comp ε) ≫
      affineOpenOver (fibreGroup[G, L, hcomm]).X hU).left = (L.one (𝟙 _)).val := by
    rw [hunit k]
    exact one_left_eq_one_val G L hcomm
  obtain ⟨dv, hdv⟩ := (chartTangent_bijective _ (affineOpenOver _ hU)
    ((Algebra.ofId k k).comp ε) hj (hunit k) k).2 (tangentPoint G L v)
  exact (appLE_chartPoint (fibreGroup[G, L, hcomm]).X hU
    (squareZeroPoint ((Algebra.ofId k k).comp ε) dv) _ (congrArg Subtype.val hdv).symm).1

end AbelianDeformTwistNormalizationStepsProofs

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformTwistNormalization
