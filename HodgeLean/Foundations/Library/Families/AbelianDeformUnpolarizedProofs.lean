module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyDefs
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomology
import all HodgeLean.Foundations.Library.Families.AbelianDeformCohomologySuppliersProofs
import HodgeLean.Foundations.Library.Families.AbelianDeformGluing
import HodgeLean.Foundations.Library.Families.AbelianDeformMorphism
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Hom_isAffineOpen_preimage_and_isPushout_of_isPullback
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isClosedImmersion_and_surjective_and_isProper_of_isPullback_of_surjective
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Monoidal.CommGrp_
import Mathlib.RingTheory.Kaehler.TensorProduct
meta import Batteries.Tactic.OpenPrivate

public import HodgeLean.Foundations.Library.Families.AbelianDeformClosedFibreProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformClosedFibreProofs
public import HodgeLean.Foundations.Library.Families.AbelianDeformAffineCoordinatesProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformAffineCoordinatesProofs
public import HodgeLean.Foundations.Library.Families.AbelianDeformCechRefinementProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformCechRefinementProofs

public import HodgeLean.Foundations.Library.Families.AbelianDeformDoublingComparison

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized

open AbelianDeformGluing AbelianDeformMorphism

universe u v

local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom

private theorem exists_morphismCover_of_compactSpace
    {V W : Scheme.{u}} [CompactSpace V] (m : V ⟶ W)
    (K : V.OrderedAffineCover) (J : W.OrderedAffineCover) :
    Nonempty (MorphismCover m K J) := by
  classical
  have chart (x : V) :
      ∃ a b U, IsAffineOpen U ∧ x ∈ U ∧ U ≤ K.U a ∧ U ≤ m ⁻¹ᵁ J.U b := by
    have hK : x ∈ ⨆ a, K.U a := K.iSup_eq_top.symm ▸ Opens.mem_top x
    have hJ : m x ∈ ⨆ b, J.U b := J.iSup_eq_top.symm ▸ Opens.mem_top (m x)
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hK
    obtain ⟨b, hb⟩ := Opens.mem_iSup.mp hJ
    obtain ⟨U, hU, hx, hle⟩ := exists_isAffineOpen_mem_and_subset
      (U := K.U a ⊓ m ⁻¹ᵁ J.U b) (x := x) ⟨ha, hb⟩
    exact ⟨a, b, U, hU, hx, hle.trans inf_le_left, hle.trans inf_le_right⟩
  choose a b U hU hx ha hb using chart
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : V => (U x : Set V))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let P : V.OrderedAffineCover :=
    { «ι» := ↥s
      instLinearOrder := LinearOrder.lift' (Fintype.equivFin ↥s) (Fintype.equivFin ↥s).injective
      U := fun j => U j
      isAffineOpen := fun j => hU j
      iSup_eq_top := eq_top_iff.mpr fun x _ => by
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
        obtain ⟨hjs, hxj⟩ := Set.mem_iUnion.mp hj
        exact Opens.mem_iSup.mpr ⟨⟨j, hjs⟩, hxj⟩ }
  exact ⟨⟨P, ⟨fun j => a j, fun j => ha j⟩, fun j => b j, fun j => hb j⟩⟩

private theorem exists_subordinateAffineCover
    {V W : Scheme.{u}} [CompactSpace V] {J : Type*} [Finite J]
    (maps : J → (V ⟶ W)) (K : W.OrderedAffineCover) :
    ∃ (P : V.OrderedAffineCover) (chart : J → P.ι → K.ι),
      ∀ j i, P.U i ≤ (maps j) ⁻¹ᵁ K.U (chart j i) := by
  classical
  have memChart (x : V) (j : J) : ∃ i, maps j x ∈ K.U i :=
    Opens.mem_iSup.mp (K.iSup_eq_top.symm ▸ Opens.mem_top (maps j x))
  choose chart hchart using memChart
  have neighborhood (x : V) :
      ∃ U : V.Opens, IsAffineOpen U ∧ x ∈ U ∧ ∀ j, U ≤ (maps j) ⁻¹ᵁ K.U (chart x j) := by
    let Wₓ : V.Opens := ⨅ j, (maps j) ⁻¹ᵁ K.U (chart x j)
    have hx : x ∈ Wₓ := by
      change x ∈ ((⨅ j, (maps j) ⁻¹ᵁ K.U (chart x j) : V.Opens) : Set V)
      rw [Opens.coe_iInf, Set.mem_iInter]
      exact fun j => hchart x j
    obtain ⟨U, hU, hmem, hle⟩ := exists_isAffineOpen_mem_and_subset hx
    have hle' : U ≤ Wₓ := hle
    exact ⟨U, hU, hmem, fun j => hle'.trans (iInf_le (fun l => (maps l) ⁻¹ᵁ K.U (chart x l)) j)⟩
  choose U hU hx hle using neighborhood
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : V => (U x : Set V))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let P : V.OrderedAffineCover :=
    { «ι» := ↥s
      instLinearOrder := LinearOrder.lift' (Fintype.equivFin ↥s) (Fintype.equivFin ↥s).injective
      U := fun i => U i
      isAffineOpen := fun i => hU i
      iSup_eq_top := eq_top_iff.mpr fun x _ => by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
        obtain ⟨his, hxi⟩ := Set.mem_iUnion.mp hi
        exact Opens.mem_iSup.mpr ⟨⟨i, his⟩, hxi⟩ }
  exact ⟨P, fun j i => chart i j, fun j i => hle i j⟩

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "dbl[" X "]" => CategoryTheory.CartesianMonoidalCategory.lift (𝟙 X) (𝟙 X) ≫ μ[X]

private theorem isPullback_comp_mono
    {C : Type u} [Category C] {P X Y Z W : C} {a : P ⟶ X} {b : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (i : Z ⟶ W) [Mono i] (h : IsPullback a b f g) :
    IsPullback a b (f ≫ i) (g ≫ i) := by
  have bottom : IsPullback g (𝟙 Y) i (g ≫ i) := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by rw [Category.id_comp])
      (fun s => s.snd) (fun s => ?_) (fun s => Category.comp_id _) (fun s m _ hm => ?_))
    · apply (cancel_mono i).1
      rw [Category.assoc, ← s.condition]
    · exact (Category.comp_id m).symm.trans hm
  simpa only [Category.comp_id] using h.paste_vert bottom

private noncomputable def pullbackCommGrp {S T : Scheme.{u}} (f : T ⟶ S)
    (A : CommGrp (Over S)) : CommGrp (Over T) :=
  let F := Over.pullback f
  letI : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
  letI : F.Braided := Functor.Braided.ofChosenFiniteProducts F
  F.mapCommGrp.obj A

private theorem pullbackCommGrp_doubling {S T : Scheme.{u}} (f : T ⟶ S) (A : CommGrp (Over S)) :
    (Over.pullback f).map (dbl[A.X]) = dbl[(pullbackCommGrp f A).X] := by
  let F := Over.pullback f
  letI : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
  change F.map (dbl[A.X]) =
    CartesianMonoidalCategory.lift (𝟙 (F.obj A.X)) (𝟙 (F.obj A.X)) ≫
      Functor.LaxMonoidal.μ F A.X A.X ≫ F.map μ[A.X]
  have hdiag := Functor.Monoidal.lift_μ F (𝟙 A.X) (𝟙 A.X)
  rw [F.map_id A.X] at hdiag
  rw [F.map_comp, ← Category.assoc, hdiag]

private theorem pullback_map_left_fst {S T : Scheme.{u}} (f : T ⟶ S)
    {A B : Over S} (m : A ⟶ B) :
    ((Over.pullback f).map m).left ≫ pullback.fst B.hom f = pullback.fst A.hom f ≫ m.left := by
  simp only [Over.pullback_map_left, pullback.lift_fst]

open Opposite AbelianDeformCohomology
open Stacks.CategoryTheory.CechComplex (inter inter_eq_iInf interMap)

local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π

private noncomputable def structureCechPullbackOfCharts
    {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} (f : Y ⟶ X)
    (K : X.left.OrderedAffineCover) (L : Y.left.OrderedAffineCover)
    (chart : L.ι → K.ι) (hchart : ∀ i, L.U i ≤ f.left ⁻¹ᵁ K.U (chart i)) :
    CechPullback f K L := by
  have tupleMapsTo (n : ℕ) (s : Fin (n + 1) → L.ι) :
      inter L.U s ≤ f.left ⁻¹ᵁ inter K.U (chart ∘ s) := by
    rw [inter_eq_iInf, inter_eq_iInf]
    intro y hy
    change y ∈ ((⨅ i, L.U (s i) : Y.left.Opens) : Set Y.left) at hy
    change f.left y ∈ ((⨅ i, K.U (chart (s i)) : X.left.Opens) : Set X.left)
    rw [Opens.coe_iInf, Set.mem_iInter] at hy ⊢
    exact fun i => hchart (s i) (hy i)
  let pull (n : ℕ) (s : Fin (n + 1) → L.ι) :
      (structureSections X).obj (op (inter K.U (chart ∘ s))) ⟶
        (structureSections Y).obj (op (inter L.U s)) :=
    letI := sectionAlg X.hom (inter K.U (chart ∘ s))
    letI := sectionAlg Y.hom (inter L.U s)
    ModuleCat.ofHom (pullSections f.left f.w (tupleMapsTo n s)).toLinearMap
  let component (n : ℕ) : (structureCech X K).X n ⟶ (structureCech Y L).X n :=
    Stacks.CategoryTheory.CechComplex.lift L.U (structureSections Y) fun s =>
      cechπ K.U (structureSections X) n (chart ∘ s) ≫ pull n s
  have component_π (n : ℕ) (s : Fin (n + 1) → L.ι) :
      component n ≫ cechπ L.U (structureSections Y) n s =
        cechπ K.U (structureSections X) n (chart ∘ s) ≫ pull n s :=
    Stacks.CategoryTheory.CechComplex.lift_comp_π L.U (structureSections Y) _ s
  refine ⟨chart, hchart, tupleMapsTo, ⟨component, ?_⟩, ?_⟩
  · intro n m hnm
    change n + 1 = m at hnm
    subst m
    apply Stacks.CategoryTheory.CechComplex.hom_ext L.U (structureSections Y)
    intro s
    rw [Category.assoc, Category.assoc, Stacks.CategoryTheory.CechComplex.d_comp_π,
      component_π, ← Category.assoc, Stacks.CategoryTheory.CechComplex.d_comp_π,
      Preadditive.comp_sum, Preadditive.sum_comp]
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    refine Finset.sum_congr rfl fun i _ => congrArg (fun a => (-1 : ℤ) ^ (i : ℕ) • a) ?_
    rw [← Category.assoc, component_π, Category.assoc, Category.assoc]
    apply congrArg (fun a => cechπ K.U (structureSections X) n (chart ∘ (s ∘ i.succAbove)) ≫ a)
    apply ConcreteCategory.hom_ext
    intro a
    change ((f.left.appLE _ _ (tupleMapsTo n (s ∘ i.succAbove)) ≫
      Y.left.presheaf.map (interMap L.U s i.succAbove).op).hom a) =
        ((X.left.presheaf.map (interMap K.U (chart ∘ s) i.succAbove).op ≫
          f.left.appLE _ _ (tupleMapsTo (n + 1) s)).hom a)
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
    rfl
  · intro n s z
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (component_π n s)) z

set_option maxHeartbeats 400000 in
private theorem invariantTangent_Cech_doubling_aux
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    {K : X.left.OrderedAffineCover} (F : MorphismCover (dbl[X]).left K K)
    (hm : (dbl[X]).left ≫ (X.hom ≫ σ[(π : R' →+* R)]) = X.hom ≫ σ[(π : R' →+* R)])
    (T : ComparisonMaps (p := X.hom ≫ σ[(π : R' →+* R)])
      (q := X.hom ≫ σ[(π : R' →+* R)]) (dbl[X]).left hm (RingHom.ker (π : R' →+* R)) F) :
    let p := X.hom ≫ σ[(π : R' →+* R)]
    let I := RingHom.ker (π : R' →+* R)
    let C := derivationCech p I K
    let D := morphismCech (p := p) (q := p) (dbl[X]).left I F
    ∃ r : C.homology 2 →ₗ[R'] D.homology 2, Function.Injective r ∧
      ∀ x, (HomologicalComplex.homologyMap T.source 2).hom x = (2 : R') • r x ∧
        (HomologicalComplex.homologyMap T.target 2).hom x = (4 : R') • r x := by
  let A : CommGrp (Over (Spec (CommRingCat.of R))) := ⟨X⟩
  let ρSpec := σ[(ρ : R →+* k)]
  let A₀ := pullbackCommGrp ρSpec A
  let φ : A₀.X.left ⟶ X.left := pullback.fst X.hom ρSpec
  have hφ : IsPullback φ A₀.X.hom X.hom ρSpec := IsPullback.of_hasPullback X.hom ρSpec
  letI : Smooth A₀.X.hom := inferInstanceAs (Smooth (pullback.snd X.hom ρSpec))
  letI : IsProper A₀.X.hom := inferInstanceAs (IsProper (pullback.snd X.hom ρSpec))
  letI : A₀.X.left.IsSeparated := by
    constructor
    rw [← terminal.comp_from A₀.X.hom]
    infer_instance
  letI : GeometricallyIntegral A₀.X.hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd X.hom ρSpec))
  let πSpec := σ[(π : R' →+* R)]
  letI : IsClosedImmersion πSpec := IsClosedImmersion.spec_of_surjective _ hπ
  let ρ' := ρ.comp π
  letI : Algebra R' k := ρ'.toRingHom.toAlgebra
  have hρπ : σ[algebraMap R' k] = ρSpec ≫ πSpec :=
    Spec.map_comp (CommRingCat.ofHom (π : R' →+* R)) (CommRingCat.ofHom (ρ : R →+* k))
  have hφ' : IsPullback φ A₀.X.hom (X.hom ≫ πSpec) (σ[algebraMap R' k]) := by
    rw [hρπ]
    exact isPullback_comp_mono πSpec hφ
  have affineSections (U : X.left.Opens) (hU : IsAffineOpen U) :=
    AbelianDeformClosedFibreProofs.pullback_affine_sections_equiv (X.hom ≫ πSpec) A₀.X.hom φ hφ' U hU
  have hAffine (U : X.left.Opens) (hU : IsAffineOpen U) : IsAffineOpen (φ ⁻¹ᵁ U) :=
    (affineSections U hU).1
  have hdouble : (dbl[A₀.X]).left ≫ φ = φ ≫ (dbl[X]).left := by
    have w := pullback_map_left_fst ρSpec (dbl[A.X])
    rw [pullbackCommGrp_doubling ρSpec A] at w
    exact w
  let K₀ := AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K
  let F₀ : MorphismCover (dbl[A₀.X]).left K₀ K₀ := AbelianDeformClosedFibreProofs.preimageMorphismCover φ φ hdouble hAffine hAffine F
  let identityCech := structureCechPullbackOfCharts (𝟙 A₀.X) K₀ F₀.cover F₀.source.index (fun i => by
    change F₀.cover.U i ≤ (𝟙 A₀.X.left) ⁻¹ᵁ K₀.U (F₀.source.index i)
    rw [Scheme.Hom.id_preimage]
    exact F₀.source.le_open i)
  have identityInjective : Function.Injective (identityCech.onH 2) :=
    AbelianDeformCechRefinementProofs.structureCech_degreeTwo_refinement_injective A₀.X K₀ F₀.cover identityCech
  let doublingCech := structureCechPullbackOfCharts (dbl[A₀.X]) K₀ F₀.cover F₀.target F₀.le_preimage
  letI : IsProper (A₀.X ⊗ A₀.X).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  letI : CompactSpace (A₀.X ⊗ A₀.X).left :=
    QuasiCompact.compactSpace_of_compactSpace (A₀.X ⊗ A₀.X).hom
  let productMaps : Fin 3 → ((A₀.X ⊗ A₀.X).left ⟶ A₀.X.left) :=
    ![(CartesianMonoidalCategory.fst A₀.X A₀.X).left,
      (CartesianMonoidalCategory.snd A₀.X A₀.X).left, (μ[A₀.X]).left]
  obtain ⟨P, productChart, hproductChart⟩ := exists_subordinateAffineCover productMaps K₀
  obtain ⟨kunneth⟩ := abelian_Cech_kunneth A₀.X K₀ P
    (fun i => ⟨productChart 0 i, hproductChart 0 i⟩)
    (fun i => ⟨productChart 1 i, hproductChart 1 i⟩)
  let multiplicationCech := structureCechPullbackOfCharts μ[A₀.X] K₀ P (productChart 2) (hproductChart 2)
  obtain ⟨_, _, structureDoubling⟩ :=
    abelian_H2_eq_exteriorSquare_H1 A₀.X K₀ P F₀.cover kunneth multiplicationCech doublingCech identityCech
  obtain ⟨unitOpen, unitAffine, unitSections, unitChart⟩ :=
    AbelianDeformAffineCoordinatesProofs.exists_affineOpenOver_unit A₀
  letI := sectionAlg A₀.X.hom unitOpen
  let p := X.hom ≫ πSpec
  let I := RingHom.ker (π : R' →+* R)
  haveI : Algebra.FiniteType k Γ(A₀.X.left, unitOpen) :=
    (A₀.X.hom.finiteType_appLE (isAffineOpen_top _) unitAffine le_top).comp
      (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
        (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.surjective)
  obtain ⟨coordinates⟩ :=
    exists_augmentation_derivation_tensorCoordinates (I := I) unitSections
  obtain ⟨eC, eD, hsource, htarget⟩ :=
    exists_closedFibre_doubling_cochain_comparison ρ' I hsmall A₀ p φ hφ'
      (dbl[X]).left hm hdouble F hAffine T identityCech doublingCech rfl rfl
      unitAffine unitSections unitChart coordinates
  exact doubling_homology_of_cochain_comparison (ρ' : R' →+* k) coordinates.coefficients
    identityCech.cochain doublingCech.cochain identityInjective structureDoubling
    T.source T.target eC eD hsource htarget


/-- In invariant tangent coordinates on the fibre at `ρ`, affine refinement
induces an injective comparison. The differential of doubling multiplies the
source comparison by two. Pullback on degree-two structure sheaf cohomology
multiplies the target comparison by four.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem invariantTangent_Cech_doubling
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    {K : X.left.OrderedAffineCover} (F : MorphismCover (dbl[X]).left K K)
    (hm : (dbl[X]).left ≫ (X.hom ≫ σ[(π : R' →+* R)]) = X.hom ≫ σ[(π : R' →+* R)])
    (T : ComparisonMaps (p := X.hom ≫ σ[(π : R' →+* R)])
      (q := X.hom ≫ σ[(π : R' →+* R)]) (dbl[X]).left hm (RingHom.ker (π : R' →+* R)) F) :
    let p := X.hom ≫ σ[(π : R' →+* R)]
    let I := RingHom.ker (π : R' →+* R)
    let C := derivationCech p I K
    let D := morphismCech (p := p) (q := p) (dbl[X]).left I F
    ∃ r : C.homology 2 →ₗ[R'] D.homology 2, Function.Injective r ∧
      ∀ x, (HomologicalComplex.homologyMap T.source 2).hom x = (2 : R') • r x ∧
        (HomologicalComplex.homologyMap T.target 2).hom x = (4 : R') • r x :=
  invariantTangent_Cech_doubling_aux π ρ hπ hsmall X F hm T

theorem abelian_scheme_obstruction_eq_zero_aux
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    {K : X.left.OrderedAffineCover} (A : LiftAtlas (π : R' →+* R) X.hom K)
    (e : A.Transitions) :
    let C := derivationCech
      (X.hom ≫ Spec.map (CommRingCat.ofHom (π : R' →+* R))) (RingHom.ker (π : R' →+* R)) K
    ∀ z : C.cycles 2, e.RepresentsDefect z → (C.homologyπ 2).hom z = 0 := by
  dsimp only
  intro z hz
  let q : R' →+* R := π
  have hker : RingHom.ker q ≤ RingHom.ker (ρ.comp π : R' →+* k) := by
    intro x hx
    change ρ (π x) = 0
    rw [show π x = 0 from hx, map_zero]
  have hI : RingHom.ker q * RingHom.ker q = ⊥ :=
    le_bot_iff.mp ((Ideal.mul_mono le_rfl hker).trans_eq hsmall)
  letI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨F⟩ := exists_morphismCover_of_compactSpace (dbl[X]).left K K
  obtain ⟨T, _, _, _, _, hcompare⟩ :=
    scheme_obstruction_natural_for_morphism q hπ hI X.hom X.hom (dbl[X]).left
      (Over.w (dbl[X])) F A A e e z z hz hz
  obtain ⟨r, hr, hmaps⟩ := invariantTangent_Cech_doubling π ρ hπ hsmall X F _ T
  let x := ((derivationCech (X.hom ≫ σ[q]) (RingHom.ker q) K).homologyπ 2).hom z
  obtain ⟨hsource, htarget⟩ := hmaps x
  have heq : (4 : R') • r x = (2 : R') • r x := htarget.symm.trans (hcompare.trans hsource)
  have htwo_add : (2 : R') + 2 = 4 := by norm_num
  have hzero : (2 : R') • r x = 0 := by
    apply add_left_cancel (a := (2 : R') • r x)
    rw [← add_smul, htwo_add, add_zero, heq]
  have hunit_k : IsUnit (2 : k) := isUnit_iff_ne_zero.mpr two_ne_zero
  have hunit : IsUnit (2 : R') := by
    simpa only [map_ofNat] using hunit_k.map (algebraMap k R')
  exact hr (by simpa only [map_zero] using hunit.smul_eq_zero.mp hzero)

theorem exists_smooth_proper_lift_of_abelianScheme_aux
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom] :
    ∃ L : MarkedSmoothLift X.hom (π : R' →+* R), IsProper L.g := by
  let q : R' →+* R := π
  have hker : RingHom.ker q ≤ RingHom.ker (ρ.comp π : R' →+* k) := by
    intro x hx
    change ρ (π x) = 0
    rw [show π x = 0 from hx, map_zero]
  have hI : RingHom.ker q * RingHom.ker q = ⊥ := by
    apply le_bot_iff.mp
    calc
      RingHom.ker q * RingHom.ker q ≤
          RingHom.ker q * RingHom.ker (ρ.comp π : R' →+* k) := Ideal.mul_mono le_rfl hker
      _ = ⊥ := hsmall
  obtain ⟨K, A, ⟨e⟩⟩ := exists_liftAtlas_transitions_of_squareZero q hπ hI X.hom
  obtain ⟨z, hz, hglue, _⟩ := smooth_lift_obstruction_eq_zero_iff q hπ hI X.hom A e
  have hzero := abelian_scheme_obstruction_eq_zero_aux π ρ hπ hsmall X A e z hz
  obtain ⟨_, L, _, _⟩ := hglue.mp hzero
  let σ := Spec.map (CommRingCat.ofHom q)
  haveI : IsClosedImmersion σ := IsClosedImmersion.spec_of_surjective _ hπ
  haveI : Surjective σ := AbelianDeformAffineCoordinatesProofs.specMap_surjective_of_squareZero_kernel q hπ hI
  obtain ⟨_, _, _, _, proper⟩ :=
    AlgebraicGeometry.isClosedImmersion_and_surjective_and_isProper_of_isPullback_of_surjective
      σ L.pullback
  exact ⟨L, proper inferInstance inferInstance⟩


#print axioms exists_morphismCover_of_compactSpace
#print axioms exists_subordinateAffineCover
#print axioms isPullback_comp_mono
#print axioms pullbackCommGrp
#print axioms pullbackCommGrp_doubling
#print axioms pullback_map_left_fst
#print axioms structureCechPullbackOfCharts
#print axioms invariantTangent_Cech_doubling_aux
#print axioms invariantTangent_Cech_doubling
#print axioms abelian_scheme_obstruction_eq_zero_aux
#print axioms exists_smooth_proper_lift_of_abelianScheme_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized
