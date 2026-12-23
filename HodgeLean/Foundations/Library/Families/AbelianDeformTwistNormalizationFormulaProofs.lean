module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorComparisonSteps
public import HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoffDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformTwistNormalizationStepsProofs
public import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsDefs
import all HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinatesProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsTranslateProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportAffine
import all HodgeLean.Foundations.Library.Families.AbelianDeformAffineCoordinatesProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorPackagingStepsProofs
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyVanishingDefs
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCoordinates

/-! Steps for the proof of the generator cochain comparison of piece 16c on translation
representatives (unit 16, SM.b): extensionality of tensored sections and Čech cochains, the
translation formula on one coordinate open, and the formula on Čech cochains, each from the
per-chart identity `ChartTranslationIdentity`. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct
open Stacks.CategoryTheory.CechComplex (inter)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformTwistNormalizationFormulaProofs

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

/-- Over a field, an element of `Γ(φ⁻¹W) ⊗ T` is determined by its restrictions to the
preimages of the affine opens below `W`. -/
private theorem coefficient_ext_of_affine_restrict {k S : Type u} [Field k] [CommRing S]
    (ρ : S →+* k) (T : ModuleCat.{u} k) (X₀ : Over (Spec (CommRingCat.of k))) {X : Scheme.{u}}
    (φ : X₀.left ⟶ X) (W : X.Opens)
    {z z' : (coefficientFunctor ρ T).obj ((structureSections X₀).obj (Opposite.op (φ ⁻¹ᵁ W)))}
    (h : ∀ (V : X.Opens) (hVW : V ≤ W), IsAffineOpen V →
      ((coefficientFunctor ρ T).map ((structureSections X₀).map
        (homOfLE (φ.preimage_mono hVW)).op)).hom z =
      ((coefficientFunctor ρ T).map ((structureSections X₀).map
        (homOfLE (φ.preimage_mono hVW)).op)).hom z') : z = z' := by
  have hres : ∀ (V : X.Opens) (hVW : V ≤ W) (f : T →ₗ[k] k),
      (TensorProduct.rid k ((structureSections X₀).obj (Opposite.op (φ ⁻¹ᵁ V)))).toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id f ∘ₗ LinearMap.rTensor T
            ((structureSections X₀).map (homOfLE (φ.preimage_mono hVW)).op).hom =
        ((structureSections X₀).map (homOfLE (φ.preimage_mono hVW)).op).hom ∘ₗ
          (TensorProduct.rid k ((structureSections X₀).obj
            (Opposite.op (φ ⁻¹ᵁ W)))).toLinearMap ∘ₗ TensorProduct.map LinearMap.id f := by
    intro V hVW f
    refine TensorProduct.ext' fun c t => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul,
      TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul, map_smul]
  refine AbelianDeformInvariantDifferentials.tensor_ext_of_forall_rid_map
    (A := (structureSections X₀).obj (Opposite.op (φ ⁻¹ᵁ W))) (V := T) (x := z) (y := z')
    fun f => ?_
  refine TopCat.Presheaf.section_ext X₀.left.sheaf (φ ⁻¹ᵁ W) _ _ fun x hx => ?_
  obtain ⟨V, hV, hxV, hVW⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (φ.mem_preimage.mp hx)
  have hxV' : x ∈ φ ⁻¹ᵁ V := hxV
  have hzV : ((structureSections X₀).map (homOfLE (φ.preimage_mono hVW)).op).hom
        (TensorProduct.rid k _ (TensorProduct.map LinearMap.id f z)) =
      ((structureSections X₀).map (homOfLE (φ.preimage_mono hVW)).op).hom
        (TensorProduct.rid k _ (TensorProduct.map LinearMap.id f z')) := by
    have h1 : TensorProduct.rid k ((structureSections X₀).obj (Opposite.op (φ ⁻¹ᵁ V)))
          (TensorProduct.map LinearMap.id f (LinearMap.rTensor T
            ((structureSections X₀).map (homOfLE (φ.preimage_mono hVW)).op).hom z)) =
        ((structureSections X₀).map (homOfLE (φ.preimage_mono hVW)).op).hom
          (TensorProduct.rid k _ (TensorProduct.map LinearMap.id f z)) :=
      LinearMap.congr_fun (hres V hVW f) z
    have h2 : TensorProduct.rid k ((structureSections X₀).obj (Opposite.op (φ ⁻¹ᵁ V)))
          (TensorProduct.map LinearMap.id f (LinearMap.rTensor T
            ((structureSections X₀).map (homOfLE (φ.preimage_mono hVW)).op).hom z')) =
        ((structureSections X₀).map (homOfLE (φ.preimage_mono hVW)).op).hom
          (TensorProduct.rid k _ (TensorProduct.map LinearMap.id f z')) :=
      LinearMap.congr_fun (hres V hVW f) z'
    have h3 : LinearMap.rTensor T ((structureSections X₀).map
        (homOfLE (φ.preimage_mono hVW)).op).hom z = LinearMap.rTensor T ((structureSections X₀).map
          (homOfLE (φ.preimage_mono hVW)).op).hom z' := h V hVW hV
    rw [← h1, ← h2, h3]
  exact (TopCat.Presheaf.germ_res_apply X₀.left.presheaf (homOfLE (φ.preimage_mono hVW)) x hxV'
    _).symm.trans ((congrArg (X₀.left.presheaf.germ (φ ⁻¹ᵁ V) x hxV') hzV).trans
      (TopCat.Presheaf.germ_res_apply X₀.left.presheaf (homOfLE (φ.preimage_mono hVW)) x hxV' _))

/-- Elements of the tensored closed-fibre Čech cochains are determined by their components. -/
private theorem coefficientCech_ext {k S : Type u} [Field k] [CommRing S] (ρ : S →+* k)
    (T : ModuleCat.{u} k) (X₀ : Over (Spec (CommRingCat.of k)))
    (K : X₀.left.OrderedAffineCover) {n : ℕ}
    {z z' : (coefficientFunctor ρ T).obj ((structureCech X₀ K).X n)}
    (h : ∀ s, ((coefficientFunctor ρ T).map (cechπ K.U (structureSections X₀) n s)).hom z =
      ((coefficientFunctor ρ T).map (cechπ K.U (structureSections X₀) n s)).hom z') :
    z = z' := by
  let Mn := (coefficientFunctor ρ T).obj ((structureCech X₀ K).X n)
  letI : Module S (Mn : Type u) := Mn.isModule
  let fz : ModuleCat.of S S ⟶ Mn := ConcreteCategory.ofHom (C := ModuleCat S) (X := ModuleCat.of S S) (Y := Mn)
    (LinearMap.toSpanSingleton S Mn z)
  let fz' : ModuleCat.of S S ⟶ Mn := ConcreteCategory.ofHom (C := ModuleCat S) (X := ModuleCat.of S S) (Y := Mn)
    (LinearMap.toSpanSingleton S Mn z')
  have hfz : fz.hom 1 = z := LinearMap.toSpanSingleton_apply_one S Mn z
  have hfz' : fz'.hom 1 = z' := LinearMap.toSpanSingleton_apply_one S Mn z'
  have key := AbelianDeformTangentCoordinates.map_cechπ_ext (coefficientFunctor ρ T) K.U
    (structureSections X₀) fz fz' fun s =>
      ModuleCat.hom_ext (LinearMap.ext_ring (by
        change ((coefficientFunctor ρ T).map (cechπ K.U (structureSections X₀) n s)).hom
            (fz.hom 1) =
          ((coefficientFunctor ρ T).map (cechπ K.U (structureSections X₀) n s)).hom
            (fz'.hom 1)
        rw [hfz, hfz']
        exact h s))
  have h1 : fz.hom 1 = fz'.hom 1 := congrArg (fun f => f.hom (1 : S)) key
  rwa [hfz, hfz'] at h1

/-- Two restrictions of a section along the same inclusion agree. -/
private theorem presheaf_map_map_apply {Y : Scheme.{u}} {A B C : Y.Opens}
    (f : Opposite.op A ⟶ Opposite.op B) (g : Opposite.op B ⟶ Opposite.op C)
    (h : Opposite.op A ⟶ Opposite.op C) (t : Γ(Y, A)) :
    (Y.presheaf.map g).hom ((Y.presheaf.map f).hom t) = (Y.presheaf.map h).hom t := by
  rw [show h = f ≫ g from rfl, Functor.map_comp]
  rfl

/-- The per-chart identity behind the translation formula of piece 16c: on an affine open `V₀`
of the closed fibre, a derivation `d = δ(·) • m` built from a translation derivative `δ` of `v`
has translated chart coordinates `b ↦ δ_v(b) • m`. -/
@[expose] def ChartTranslationIdentity {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (I : Ideal S) (G : Over (Spec (CommRingCat.of k))) (L : RelativeGroupLaw k G.hom)
    (hcomm : letI := L.grpObjOverMk; IsCommMonObj (Over.mk G.hom))
    {U : (fibreGroup[G, L, hcomm]).X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
      Γ((fibreGroup[G, L, hcomm]).X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) (fibreGroup[G, L, hcomm])
        affineOverMap ((Algebra.ofId k A).comp ε) ≫
          affineOpenOver (fibreGroup[G, L, hcomm]).X hU = 1)
    (v : Lie G L) : Prop :=
  letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
  ∀ (V₀ : (fibreGroup[G, L, hcomm]).X.left.Opens) (hV₀ : IsAffineOpen V₀),
    letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom V₀
    ∀ (δ : Γ((fibreGroup[G, L, hcomm]).X.left, V₀) → Γ((fibreGroup[G, L, hcomm]).X.left, V₀)),
      AbelianDeformInvariantDifferentials.IsTranslationDerivative G L v V₀ δ →
      ∀ (m : Γ((fibreGroup[G, L, hcomm]).X.left, V₀) ⊗[k] I)
        (d : Derivation k Γ((fibreGroup[G, L, hcomm]).X.left, V₀)
          (Γ((fibreGroup[G, L, hcomm]).X.left, V₀) ⊗[k] I)),
        (∀ f, d f = δ f • m) →
        ∀ b, AbelianDeformAffineCoordinatesProofs.translatedAffineChartCoordinates
            (fibreGroup[G, L, hcomm]) (affineOpenOver (fibreGroup[G, L, hcomm]).X hU) ε
            (hunit Γ((fibreGroup[G, L, hcomm]).X.left, V₀))
            (affineOpenOver (fibreGroup[G, L, hcomm]).X hV₀) d b =
          ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).hom.hom
            (((tangentPoint G L v).val.appLE U ⊤
              (AbelianDeformTwistNormalization.AbelianDeformTwistNormalizationStepsProofs.top_le_tangentPoint_preimage G L hcomm hU
                ε hunit v)).hom b)).snd • m

/-- The translation formula of piece 16c on one open `W₀` with affine closed-fibre preimage,
given the per-chart identity `hchart`: a compatible derivation `D` that sends `h` to `y ⊗ a`
with `φ^* y = x' · d` (`d` the translation coefficient of `φ^* h`) has coordinates `x' ⊗ w`. -/
private theorem coordinateFamily_tangentTranslation_eq
    {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (G : Over (Spec (CommRingCat.of k))) (L : RelativeGroupLaw k G.hom)
    (hcomm : letI := L.grpObjOverMk; IsCommMonObj (Over.mk G.hom)) {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (φ : (fibreGroup[G, L, hcomm]).X.left ⟶ X)
    (hφ : IsPullback φ (fibreGroup[G, L, hcomm]).X.hom p (σ[(ρ : S →+* k)]))
    (hsurj : ∀ V : X.Opens, IsAffineOpen V → Function.Surjective (φ.app V))
    (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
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
    (e : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
      AbelianDeformTangentCoordinates.DerivationCoordinateFamily (ρ : S →+* k)
        coordinates.coefficients (fibreGroup[G, L, hcomm]).X p I φ)
    (he : AbelianDeformTangentCoordinates.IsDerivationTensorCoordinates ρ I
      (fibreGroup[G, L, hcomm]) p φ hU ε hunit coordinates e)
    (v : Lie G L) (a : I)
    (w : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U; coordinates.coefficients)
    (hw : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
      ∀ (hpv : ⊤ ≤ (tangentPoint G L v).val ⁻¹ᵁ U)
        (b : Γ((fibreGroup[G, L, hcomm]).X.left, U)),
        coordinates.evaluate b w =
          ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).hom.hom
            (((tangentPoint G L v).val.appLE U ⊤ hpv).hom b)).snd • a)
    (hchart : ChartTranslationIdentity I G L hcomm hU ε hunit v)
    (W₀ : X.Opens) (hW₀ : IsAffineOpen (φ ⁻¹ᵁ W₀))
    (D : (derivationPresheaf p I).obj (Opposite.op W₀))
    (x' : Γ((fibreGroup[G, L, hcomm]).X.left, φ ⁻¹ᵁ W₀))
    (hD : ∀ (V : X.Opens) (hVW : V ≤ W₀) (hV : IsAffineOpen V) (h y : Γ(X, V))
        (d : Γ((fibreGroup[G, L, hcomm]).X.left, φ ⁻¹ᵁ V))
        (hopen : pullback.fst G.hom (SquareZero.toBase k k) ⁻¹ᵁ (φ ⁻¹ᵁ V) ≤
          L.mulRight (SquareZero.toBase k k)
            ⟨(tangentPoint G L v).val, (tangentPoint G L v).property.1⟩ ⁻¹ᵁ (φ ⁻¹ᵁ V)),
        ((L.mulRight (SquareZero.toBase k k)
            ⟨(tangentPoint G L v).val, (tangentPoint G L v).property.1⟩).appLE (φ ⁻¹ᵁ V)
            (pullback.fst G.hom (SquareZero.toBase k k) ⁻¹ᵁ (φ ⁻¹ᵁ V)) hopen).hom
            ((φ.app V).hom h) =
          ((pullback.fst G.hom (SquareZero.toBase k k)).app (φ ⁻¹ᵁ V)).hom ((φ.app V).hom h) +
            epsilonSection G (pullback.fst G.hom (SquareZero.toBase k k) ⁻¹ᵁ (φ ⁻¹ᵁ V)) *
              ((pullback.fst G.hom (SquareZero.toBase k k)).app (φ ⁻¹ᵁ V)).hom d →
        (φ.app V).hom y =
          ((fibreGroup[G, L, hcomm]).X.left.presheaf.map
            (homOfLE (φ.preimage_mono hVW)).op).hom x' * d →
        letI := sectionAlg p V
        D.val ⟨V, hVW, hV⟩ h = y ⊗ₜ[S] a) :
    letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
    letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom (φ ⁻¹ᵁ W₀)
    (e W₀ hW₀).hom.hom D = x' ⊗ₜ[k] w := by
  let _ := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
  let _ := sectionAlg (fibreGroup[G, L, hcomm]).X.hom (φ ⁻¹ᵁ W₀)
  refine coefficient_ext_of_affine_restrict (ρ : S →+* k) coordinates.coefficients _ φ W₀
    fun V hVW hV => ?_
  have hV₀ : IsAffineOpen (φ ⁻¹ᵁ V) := hAffine V hV
  let _ := sectionAlg (fibreGroup[G, L, hcomm]).X.hom (φ ⁻¹ᵁ V)
  let _ : Algebra k Γ(G.left, φ ⁻¹ᵁ V) := sectionAlg G.hom (φ ⁻¹ᵁ V)
  let _ := sectionAlg p V
  let δ : Derivation k Γ((fibreGroup[G, L, hcomm]).X.left, φ ⁻¹ᵁ V)
      (Γ((fibreGroup[G, L, hcomm]).X.left, φ ⁻¹ᵁ V) ⊗[k] k) :=
    AbelianDeformInvariantDifferentialsSupportAffine.transDeriv G L k
      (tangentPoint G L v) (φ ⁻¹ᵁ V) hV₀
  have hδ := AbelianDeformInvariantDifferentialsSupportAffine.isTranslationDerivative_transDeriv
    G L v (φ ⁻¹ᵁ V) hV₀
  let xV : Γ((fibreGroup[G, L, hcomm]).X.left, φ ⁻¹ᵁ V) :=
    ((fibreGroup[G, L, hcomm]).X.left.presheaf.map (homOfLE (φ.preimage_mono hVW)).op).hom x'
  let m : Γ((fibreGroup[G, L, hcomm]).X.left, φ ⁻¹ᵁ V) ⊗[k] I := xV ⊗ₜ a
  let d' : Derivation k Γ((fibreGroup[G, L, hcomm]).X.left, φ ⁻¹ᵁ V)
      (Γ((fibreGroup[G, L, hcomm]).X.left, φ ⁻¹ᵁ V) ⊗[k] I) :=
    ((LinearMap.toSpanSingleton _ _ m).comp
      (TensorProduct.AlgebraTensorModule.rid k Γ((fibreGroup[G, L, hcomm]).X.left, φ ⁻¹ᵁ V)
        Γ((fibreGroup[G, L, hcomm]).X.left, φ ⁻¹ᵁ V)).toLinearMap).compDer δ
  have hrid : ∀ t : Γ((fibreGroup[G, L, hcomm]).X.left, φ ⁻¹ᵁ V) ⊗[k] k,
      TensorProduct.AlgebraTensorModule.rid k Γ((fibreGroup[G, L, hcomm]).X.left, φ ⁻¹ᵁ V)
        Γ((fibreGroup[G, L, hcomm]).X.left, φ ⁻¹ᵁ V) t = TensorProduct.rid k _ t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul c r => rfl
    | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  have hd' : ∀ f, d' f = TensorProduct.rid k _ (δ f) • m := fun f => by
    change TensorProduct.AlgebraTensorModule.rid k _ _ (δ f) • m = _
    rw [hrid]
  obtain ⟨cV, hcV, -⟩ := AbelianDeformClosedFibreProofs.exists_closedFibre_derivation_on_sections
    p (fibreGroup[G, L, hcomm]).X.hom φ hV ρ I hI hφ
  have happ : ∀ t : Γ(X, V), (φ.appLE V (φ ⁻¹ᵁ V) le_rfl).hom t = (φ.app V).hom t := fun t => by
    rw [Scheme.Hom.app_eq_appLE]
  have hdc : ∀ g, d' ((φ.appLE V (φ ⁻¹ᵁ V) le_rfl).hom g) = cV (D.val ⟨V, hVW, hV⟩ g) := by
    intro g
    obtain ⟨y, hy⟩ := hsurj V hV (xV * TensorProduct.rid k _ (δ ((φ.app V).hom g)))
    have hy' : (φ.app V).hom y = xV * TensorProduct.rid k _ (δ ((φ.app V).hom g)) := hy
    rw [hD V hVW hV g y _ hδ.fst (hδ.snd ((φ.app V).hom g)) hy', hcV, hd', happ, happ, hy',
      TensorProduct.smul_tmul', smul_eq_mul, mul_comm]
  have hc := he.chart W₀ hW₀ V hVW hV hV₀ cV.toAddMonoidHom hcV D d' hdc
  apply (coordinates.equiv Γ((fibreGroup[G, L, hcomm]).X.left, φ ⁻¹ᵁ V)).injective
  let _ : Module Γ((fibreGroup[G, L, hcomm]).X.left, U)
      (Γ((fibreGroup[G, L, hcomm]).X.left, φ ⁻¹ᵁ V) ⊗[k] I) :=
    Module.compHom _ ((Algebra.ofId k Γ((fibreGroup[G, L, hcomm]).X.left, φ ⁻¹ᵁ V)).comp
      ε).toRingHom
  refine hc.trans (Derivation.ext fun b => ?_)
  rw [hchart (φ ⁻¹ᵁ V) hV₀ _ hδ m d' hd' b]
  change _ = coordinates.equiv Γ((fibreGroup[G, L, hcomm]).X.left, φ ⁻¹ᵁ V) (xV ⊗ₜ[k] w) b
  rw [coordinates.equiv_tmul, hw (AbelianDeformTwistNormalization.AbelianDeformTwistNormalizationStepsProofs.top_le_tangentPoint_preimage
    G L hcomm hU ε hunit v) b, TensorProduct.tmul_smul]

/-- The formula clause of `exists_closedFibre_generator_cochain_comparison_tangentTranslation`
for the Čech isomorphism of a natural coordinate family with translated chart coordinates, given
the per-chart identity `hchart`. -/
theorem derivationCechIso_tangentTranslation_formula
    {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (G : Over (Spec (CommRingCat.of k))) (L : RelativeGroupLaw k G.hom)
    (hcomm : letI := L.grpObjOverMk; IsCommMonObj (Over.mk G.hom))
    [(fibreGroup[G, L, hcomm]).X.left.IsSeparated] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (φ : (fibreGroup[G, L, hcomm]).X.left ⟶ X)
    (hφ : IsPullback φ (fibreGroup[G, L, hcomm]).X.hom p (σ[(ρ : S →+* k)]))
    {K : X.OrderedAffineCover}
    (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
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
    (e : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
      AbelianDeformTangentCoordinates.DerivationCoordinateFamily (ρ : S →+* k)
        coordinates.coefficients (fibreGroup[G, L, hcomm]).X p I φ)
    (he : AbelianDeformTangentCoordinates.IsDerivationTensorCoordinates ρ I
      (fibreGroup[G, L, hcomm]) p φ hU ε hunit coordinates e)
    (x : (structureCech (fibreGroup[G, L, hcomm]).X
      (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K)).X 1)
    (v : Lie G L) (a : I)
    (w : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U; coordinates.coefficients)
    (hw : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
      ∀ (hpv : ⊤ ≤ (tangentPoint G L v).val ⁻¹ᵁ U)
        (b : Γ((fibreGroup[G, L, hcomm]).X.left, U)),
        coordinates.evaluate b w =
          ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).hom.hom
            (((tangentPoint G L v).val.appLE U ⊤ hpv).hom b)).snd • a)
    (hchart : ChartTranslationIdentity I G L hcomm hU ε hunit v)
    (ξ : (derivationCech p I K).X 1)
    (hξ : ∀ (s : Fin 2 → K.ι)
        (W : {W : X.Opens // W ≤ inter K.U s ∧ IsAffineOpen W})
        (hW : φ ⁻¹ᵁ W.val ≤
          inter (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K).U s)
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
            ((cechπ (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K).U
              (structureSections (fibreGroup[G, L, hcomm]).X) 1 s).hom x) * d →
        letI := sectionAlg p W.val
        ((cechπ K.U (derivationPresheaf p I) 1 s).hom ξ).val W h = y ⊗ₜ[S] a) :
    letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
    ((AbelianDeformTangentCoordinates.derivationCechIso (ρ : S →+* k) coordinates.coefficients
      (fibreGroup[G, L, hcomm]).X p I φ hAffine K e he.natural).hom.f 1).hom ξ =
        x ⊗ₜ[k] w := by
  let _ := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
  let _ : ∀ V : (fibreGroup[G, L, hcomm]).X.left.Opens,
      Algebra k Γ((fibreGroup[G, L, hcomm]).X.left, V) := fun V =>
    sectionAlg (fibreGroup[G, L, hcomm]).X.hom V
  have hsurj : ∀ V : X.Opens, IsAffineOpen V → Function.Surjective (φ.app V) := by
    have : IsClosedImmersion φ :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion) hφ.flip
        (IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (ρ : S →+* k)) fun c =>
          ⟨algebraMap k S c, ρ.commutes c⟩)
    exact fun V hV => φ.app_surjective V hV
  refine coefficientCech_ext (ρ : S →+* k) coordinates.coefficients _
    (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K) fun s => ?_
  have hW₀ := AbelianDeformTangentCoordinates.isAffineOpen_preimage_inter φ hAffine K s
  have hpre := AbelianDeformTangentCoordinates.preimage_inter φ K.U s
  let πx := (cechπ (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K).U
    (structureSections (fibreGroup[G, L, hcomm]).X) 1 s).hom x
  let x' : Γ((fibreGroup[G, L, hcomm]).X.left, φ ⁻¹ᵁ inter K.U s) :=
    ((fibreGroup[G, L, hcomm]).X.left.presheaf.map (eqToHom hpre).op).hom πx
  have hz : (e (inter K.U s) hW₀).hom.hom ((cechπ K.U (derivationPresheaf p I) 1 s).hom ξ) =
      x' ⊗ₜ[k] w :=
    coordinateFamily_tangentTranslation_eq ρ I hI G L hcomm p φ hφ hsurj hAffine hU ε
    hunit coordinates e he v a w hw hchart (inter K.U s) hW₀
    ((cechπ K.U (derivationPresheaf p I) 1 s).hom ξ) x'
    (fun V hVW hV h y d hopen htr hy => hξ s ⟨V, hVW, hV⟩
      ((φ.preimage_mono hVW).trans hpre.le) h y d hopen htr
      (hy.trans (congrArg (· * d) (presheaf_map_map_apply _ _ _ πx))))
  have hcomp := ConcreteCategory.congr_hom
    (AbelianDeformTangentCoordinates.derivationCechIso_hom_f_comp (ρ : S →+* k)
      coordinates.coefficients (fibreGroup[G, L, hcomm]).X p I φ hAffine K e he.natural 1 s) ξ
  refine hcomp.trans ?_
  change ((coefficientFunctor (ρ : S →+* k) coordinates.coefficients).map
      ((structureSections (fibreGroup[G, L, hcomm]).X).map
        (eqToIso hpre.symm).op.hom)).hom
      ((e (inter K.U s) hW₀).hom.hom ((cechπ K.U (derivationPresheaf p I) 1 s).hom ξ)) =
    πx ⊗ₜ[k] w
  rw [hz]
  change ((fibreGroup[G, L, hcomm]).X.left.presheaf.map (eqToIso hpre.symm).op.hom).hom x' ⊗ₜ[k] w =
    πx ⊗ₜ[k] w
  have hx' : ((fibreGroup[G, L, hcomm]).X.left.presheaf.map
      (eqToIso hpre.symm).op.hom).hom x' = πx := by
    refine (presheaf_map_map_apply _ _ (𝟙 _) πx).trans ?_
    rw [CategoryTheory.Functor.map_id]
    rfl
  rw [hx']
  rfl

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformTwistNormalizationFormulaProofs
