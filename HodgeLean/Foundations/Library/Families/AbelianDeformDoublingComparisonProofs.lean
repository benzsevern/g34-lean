module

public import HodgeLean.Foundations.Library.Families.AbelianDeformDoublingComparisonDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformAffineCoordinatesProofs
public import HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinates
public import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.TensorProduct.Finite

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized

open AbelianDeformGluing AbelianDeformMorphism AbelianDeformCohomology

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "dbl[" X "]" => CategoryTheory.CartesianMonoidalCategory.lift (𝟙 X) (𝟙 X) ≫ μ[X]
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom

theorem exists_augmentation_derivation_tensorCoordinates_aux
    {k B I : Type u} [Field k] [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    [AddCommGroup I] [Module k I] (ε : B →ₐ[k] k) :
    Nonempty (AugmentationDerivationCoordinates (I := I) ε) := by
  letI : Algebra B k := ε.toRingHom.toAlgebra
  let cotangent := k ⊗[B] KaehlerDifferential k B
  let tangent := Module.Dual k cotangent
  let dx (x : B) : cotangent := 1 ⊗ₜ[B] KaehlerDifferential.D k B x
  haveI : Module.Finite k cotangent := inferInstanceAs (Module.Finite k (k ⊗[B] _))
  let evaluate (x : B) : (tangent ⊗[k] I) →ₗ[k] I :=
    (LinearMap.applyₗ (dx x)).comp (dualTensorHom k cotangent I)
  refine ⟨⟨ModuleCat.of k (tangent ⊗[k] I), evaluate, ?_, ?_⟩⟩
  · intro A _ _
    letI : Module B (A ⊗[k] I) :=
      Module.compHom (A ⊗[k] I) ((Algebra.ofId k A).comp ε).toRingHom
    have hsmul (b : B) (z : A ⊗[k] I) : ε b • z = b • z :=
      (IsScalarTower.algebraMap_smul A (ε b) z).symm
    letI : IsScalarTower B k (A ⊗[k] I) := IsScalarTower.of_algebraMap_smul hsmul
    letI : IsScalarTower k B (A ⊗[k] I) := IsScalarTower.of_algebraMap_smul fun c z => by
      rw [← hsmul, ε.commutes, Algebra.algebraMap_self_apply]
    let rearrange : A ⊗[k] (tangent ⊗[k] I) ≃ₗ[k] tangent ⊗[k] (A ⊗[k] I) :=
      (TensorProduct.assoc k A tangent I).symm ≪≫ₗ
        TensorProduct.congr (TensorProduct.comm k A tangent) (LinearEquiv.refl k I) ≪≫ₗ
        TensorProduct.assoc k tangent A I
    let descend : (cotangent →ₗ[k] (A ⊗[k] I)) ≃+ Derivation k B (A ⊗[k] I) :=
      (LinearMap.liftBaseChangeEquiv k).symm.toAddEquiv.trans
        (KaehlerDifferential.linearMapEquivDerivation k B).toAddEquiv
    exact (rearrange ≪≫ₗ dualTensorHomEquiv k cotangent (A ⊗[k] I)).toAddEquiv.trans descend
  · intro A _ _ a v x
    induction v using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero, Derivation.zero_apply]
    | tmul f i =>
      change f (dx x) • (a ⊗ₜ[k] i) = a ⊗ₜ[k] (f (dx x) • i)
      exact (TensorProduct.tmul_smul _ _ _).symm
    | add v w hv hw =>
      simp only [TensorProduct.tmul_add, map_add, Derivation.add_apply, hv, hw]

theorem exists_closedFibre_doubling_cochain_comparison_aux
    {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) [X₀.X.left.IsSeparated] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (φ : X₀.X.left ⟶ X)
    (hφ : IsPullback φ X₀.X.hom p (σ[(ρ : S →+* k)]))
    (m : X ⟶ X) (hm : m ≫ p = p) (hdouble : (dbl[X₀.X]).left ≫ φ = φ ≫ m)
    {K : X.OrderedAffineCover} (F : MorphismCover m K K)
    (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    (T : ComparisonMaps (p := p) (q := p) m hm I F)
    (refinement : CechPullback (𝟙 X₀.X) (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K)
      (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover))
    (doubling : CechPullback (dbl[X₀.X]) (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K)
      (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover))
    (hrefinement : refinement.chart = F.source.index) (hdoubling : doubling.chart = F.target)
    {U : X₀.X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg X₀.X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := AbelianDeformAffineCoordinatesProofs.commGroupOfPoints
          (AbelianDeformAffineCoordinatesProofs.affineOver k A) X₀
        AbelianDeformAffineCoordinatesProofs.affineOverMap ((Algebra.ofId k A).comp ε) ≫
          AbelianDeformAffineCoordinatesProofs.affineOpenOver X₀.X hU = 1)
    (coordinates : letI := sectionAlg X₀.X.hom U
      AugmentationDerivationCoordinates (I := I) ε) :
    letI := sectionAlg X₀.X.hom U
    let E := ((MonoidalCategory.tensorRight coordinates.coefficients) ⋙
      ModuleCat.restrictScalars (ρ : S →+* k)).mapHomologicalComplex (ComplexShape.up ℕ)
    ∃ (eC : derivationCech p I K ≅ E.obj (structureCech X₀.X (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K)))
      (eD : morphismCech (p := p) (q := p) m I F ≅
        E.obj (structureCech X₀.X (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover))),
      T.source ≫ eD.hom = eC.hom ≫ ((2 : ℕ) • E.map refinement.cochain) ∧
      T.target ≫ eD.hom = eC.hom ≫ E.map doubling.cochain := by
  obtain ⟨e, he⟩ :=
    AbelianDeformTangentCoordinates.exists_closedFibre_derivationsOn_tensorCoordinates ρ I hI X₀ p
      φ hφ hU ε hunit coordinates
  obtain ⟨e', he'⟩ :=
    AbelianDeformTangentCoordinates.exists_closedFibre_derivationsAlongOn_tensorCoordinates ρ I hI
      X₀ p φ hφ m hm (dbl[X₀.X]) hdouble hU ε hunit coordinates
  exact ⟨_, _, AbelianDeformTangentCoordinates.closedFibreCech_doubling_faces ρ I hI X₀ p φ hφ m hm
    hdouble F hAffine T refinement doubling hrefinement hdoubling hU ε hunit coordinates e he e'
    he'⟩

theorem doubling_homology_of_cochain_comparison_aux
    {k S : Type u} [Field k] [CommRing S] (ρ : S →+* k) (V : ModuleCat.{u} k)
    {C₀ D₀ : CochainComplex (ModuleCat.{u} k) ℕ} (refinement doubling : C₀ ⟶ D₀)
    (hinjective : Function.Injective (HomologicalComplex.homologyMap refinement 2).hom)
    (hfour : ∀ x : C₀.homology 2, (HomologicalComplex.homologyMap doubling 2).hom x =
      (4 : k) • (HomologicalComplex.homologyMap refinement 2).hom x)
    {C D : CochainComplex (ModuleCat.{u} S) ℕ} (source target : C ⟶ D) :
    let E := ((MonoidalCategory.tensorRight V) ⋙ ModuleCat.restrictScalars ρ).mapHomologicalComplex
      (ComplexShape.up ℕ)
    ∀ (eC : C ≅ E.obj C₀) (eD : D ≅ E.obj D₀),
      source ≫ eD.hom = eC.hom ≫ ((2 : ℕ) • E.map refinement) →
      target ≫ eD.hom = eC.hom ≫ E.map doubling →
      ∃ r : C.homology 2 →ₗ[S] D.homology 2, Function.Injective r ∧
        ∀ x, (HomologicalComplex.homologyMap source 2).hom x = (2 : S) • r x ∧
          (HomologicalComplex.homologyMap target 2).hom x = (4 : S) • r x := by
  let F := MonoidalCategory.tensorRight V ⋙ ModuleCat.restrictScalars ρ
  let E := F.mapHomologicalComplex (ComplexShape.up ℕ)
  let H := HomologicalComplex.homologyFunctor (ModuleCat S) (ComplexShape.up ℕ) 2
  let H₀ := HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) 2
  letI : PreservesFiniteLimits (MonoidalCategory.tensorRight V) := inferInstance
  letI : PreservesFiniteColimits (MonoidalCategory.tensorRight V) :=
    preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight V)
  letI : PreservesFiniteLimits F := comp_preservesFiniteLimits
    (MonoidalCategory.tensorRight V) (ModuleCat.restrictScalars ρ)
  letI : PreservesFiniteColimits F := comp_preservesFiniteColimits
    (MonoidalCategory.tensorRight V) (ModuleCat.restrictScalars ρ)
  letI : F.PreservesHomology := Functor.preservesHomologyOfExact F
  change ∀ (eC : C ≅ E.obj C₀) (eD : D ≅ E.obj D₀),
    source ≫ eD.hom = eC.hom ≫ ((2 : ℕ) • E.map refinement) →
    target ≫ eD.hom = eC.hom ≫ E.map doubling →
    ∃ r : C.homology 2 →ₗ[S] D.homology 2, Function.Injective r ∧
      ∀ x, (H.map source).hom x = (2 : S) • r x ∧ (H.map target).hom x = (4 : S) • r x
  intro eC eD hsource htarget
  let aC : H.obj (E.obj C₀) ≅ F.obj (H₀.obj C₀) := (C₀.sc 2).mapHomologyIso F
  let aD : H.obj (E.obj D₀) ≅ F.obj (H₀.obj D₀) := (D₀.sc 2).mapHomologyIso F
  have naturality (f : C₀ ⟶ D₀) :
      H.map (E.map f) ≫ aD.hom = aC.hom ≫ F.map (H₀.map f) :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.up ℕ) 2).map f) F
  have hfour₀ : H₀.map doubling = (4 : ℕ) • H₀.map refinement := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (HomologicalComplex.homologyMap doubling 2).hom x =
      (4 : ℕ) • (HomologicalComplex.homologyMap refinement 2).hom x
    exact (hfour x).trans (Nat.cast_smul_eq_nsmul k 4 _)
  haveI hinj : Mono (F.map (H₀.map refinement)) := (ModuleCat.mono_iff_injective _).mpr (by
    change Function.Injective ((H₀.map refinement).hom.rTensor V)
    exact Module.Flat.rTensor_preserves_injective_linearMap _ hinjective)
  let bC := H.mapIso eC ≪≫ aC
  let bD := H.mapIso eD ≪≫ aD
  let r := bC.hom ≫ F.map (H₀.map refinement) ≫ bD.inv
  have hr : r ≫ bD.hom = bC.hom ≫ F.map (H₀.map refinement) := by
    simp only [r, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hs : H.map source = (2 : ℕ) • r := by
    apply (cancel_mono bD.hom).mp
    rw [Preadditive.nsmul_comp, hr, ← Preadditive.comp_nsmul]
    change H.map source ≫ (H.map eD.hom ≫ aD.hom) =
      (H.map eC.hom ≫ aC.hom) ≫ ((2 : ℕ) • F.map (H₀.map refinement))
    rw [← Category.assoc, ← H.map_comp, hsource, H.map_comp, H.map_nsmul,
      Category.assoc, Preadditive.nsmul_comp, naturality, ← Preadditive.comp_nsmul,
      Category.assoc, Preadditive.comp_nsmul]
  have ht : H.map target = (4 : ℕ) • r := by
    apply (cancel_mono bD.hom).mp
    rw [Preadditive.nsmul_comp, hr]
    change H.map target ≫ (H.map eD.hom ≫ aD.hom) =
      (4 : ℕ) • ((H.map eC.hom ≫ aC.hom) ≫ F.map (H₀.map refinement))
    rw [← Category.assoc, ← H.map_comp, htarget, H.map_comp, Category.assoc,
      naturality, hfour₀, F.map_nsmul, Preadditive.comp_nsmul,
      Preadditive.comp_nsmul, Category.assoc]
  refine ⟨r.hom, (ModuleCat.mono_iff_injective r).mp (show Mono r by dsimp only [r]; infer_instance), ?_⟩
  intro x
  constructor
  · calc
      (H.map source).hom x = (2 : ℕ) • r.hom x := by rw [hs, ModuleCat.hom_nsmul, LinearMap.smul_apply]
      _ = (2 : S) • r.hom x := (Nat.cast_smul_eq_nsmul S 2 _).symm
  · calc
      (H.map target).hom x = (4 : ℕ) • r.hom x := by rw [ht, ModuleCat.hom_nsmul, LinearMap.smul_apply]
      _ = (4 : S) • r.hom x := (Nat.cast_smul_eq_nsmul S 4 _).symm

#print axioms exists_augmentation_derivation_tensorCoordinates_aux
#print axioms exists_closedFibre_doubling_cochain_comparison_aux
#print axioms doubling_homology_of_cochain_comparison_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized
