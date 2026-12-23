module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Defs
public import HodgeLean.Foundations.Library.Families.AbelianDeformMorphism
import HodgeLean.Foundations.Library.BundleThom.SubcomplexChainIntersectionPullbackHelpers
import all HodgeLean.Foundations.Library.Families.AbelianDeformMorphismProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorChartChange
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCoordinates
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyVanishingDefs
import all HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinatesGlue
import all HodgeLean.Foundations.Library.Families.AbelianDeformAffineCoordinatesProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformClosedFibreProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Body4MulCoordinates
import all HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Body4MulSteps
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Homology
import HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinates
import HodgeLean.Foundations.Library.Families.AbelianDeformDoublingComparison
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_isCommutative_comp_eq_mul_of_smallExtension
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isClosedImmersion_and_surjective_and_isProper_of_isPullback_of_surjective
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Sum.Order

/-! Steps for Unit 7, body 4 (`invariant_degreeOne_defect_additive_aux`). -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.CategoryTheory.CechComplex (inter interLift interMap lift_comp_π)
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct
attribute [local instance 1100] Preorder.smallCategory

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGenerator

open AbelianDeformGluing AbelianDeformMorphism
open AbelianDeformCohomology (CechPullback cechPullbackOfCharts structureCech structureSections
  structureCech_affineRefinement_bijective)

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "BC[" ρ "]" => Over.pullback (σ[AlgHom.toRingHom ρ])
local notation "CM[" f ";" π ";" j ";" F "]" =>
  morphismCech (p := f ≫ σ[π]) (q := f ≫ σ[π]) j (RingHom.ker π) F
local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π

-- Both inclusions keep the paired chart, so the tuple coefficient map is the identity.
private def disjointMorphismCover {X Y : Scheme.{u}} {j : X ⟶ Y}
    {K : X.OrderedAffineCover} {J : Y.OrderedAffineCover} (F F' : MorphismCover j K J) :
    MorphismCover j K J where
  cover :=
    { «ι» := F.cover.ι ⊕ F'.cover.ι
      instLinearOrder := inferInstanceAs (LinearOrder (F.cover.ι ⊕ₗ F'.cover.ι))
      U := Sum.elim F.cover.U F'.cover.U
      isAffineOpen := Sum.rec F.cover.isAffineOpen F'.cover.isAffineOpen
      iSup_eq_top := by
        apply top_unique
        rw [← F.cover.iSup_eq_top]
        exact iSup_le fun i => le_iSup (Sum.elim F.cover.U F'.cover.U) (Sum.inl i) }
  source := ⟨Sum.elim F.source.index F'.source.index, Sum.rec F.source.le_open F'.source.le_open⟩
  target := Sum.elim F.target F'.target
  le_preimage := Sum.rec F.le_preimage F'.le_preimage

attribute [local instance] chartChangeModuleProducts

section Reindex

variable {S : Type u} [CommRing S] {E : Type u} [Preorder E] [HasFiniteProducts E]
    {ι₁ ι₂ : Type u} (U : ι₁ → E) (P : Eᵒᵖ ⥤ ModuleCat.{u} S) (r : ι₂ → ι₁)

private noncomputable def tupleReindex :
    (cechComplexFunctor U).obj P ⟶ (cechComplexFunctor (U ∘ r)).obj P :=
  AbelianDeformMorphism.cechComparison U (U ∘ r) r P P (fun _ => 𝟙 _) (by
    intro n s i
    let a := interMap U (r ∘ s) i.succAbove
    let b : inter U (r ∘ s) ⟶ inter U ((r ∘ s) ∘ i.succAbove) :=
      interMap (U ∘ r) s i.succAbove
    change P.map a.op ≫ 𝟙 (P.obj (Opposite.op (inter U (r ∘ s)))) =
      𝟙 (P.obj (Opposite.op (inter U ((r ∘ s) ∘ i.succAbove)))) ≫ P.map b.op
    rw [Category.comp_id, Category.id_comp, show a = b from Subsingleton.elim _ _])

private theorem tupleReindex_component (n : ℕ) (s : Fin (n + 1) → ι₂)
    (z : ((cechComplexFunctor U).obj P).X n) :
    (cechπ (U ∘ r) P n s).hom (((tupleReindex U P r).f n).hom z) =
      (cechπ U P n (r ∘ s)).hom z := by
  have h := ConcreteCategory.congr_hom
    (lift_comp_π (U ∘ r) P (fun t => cechπ U P n (r ∘ t) ≫ 𝟙 _) s) z
  refine h.trans ?_
  change (cechπ U P n (r ∘ s) ≫ 𝟙 (P.obj (Opposite.op (inter U (r ∘ s))))).hom z = _
  rw [Category.comp_id]

private theorem tupleReindex_cycles_component (n : ℕ) (s : Fin (n + 1) → ι₂)
    (z : ((cechComplexFunctor U).obj P).cycles n) :
    (cechπ (U ∘ r) P n s).hom
      ((((cechComplexFunctor (U ∘ r)).obj P).iCycles n).hom
        ((HomologicalComplex.cyclesMap (tupleReindex U P r) n).hom z)) =
      (cechπ U P n (r ∘ s)).hom ((((cechComplexFunctor U).obj P).iCycles n).hom z) := by
  rw [show (((cechComplexFunctor (U ∘ r)).obj P).iCycles n).hom
      ((HomologicalComplex.cyclesMap (tupleReindex U P r) n).hom z) =
      ((tupleReindex U P r).f n).hom ((((cechComplexFunctor U).obj P).iCycles n).hom z) from
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (tupleReindex U P r) n) z]
  exact tupleReindex_component U P r n s ((((cechComplexFunctor U).obj P).iCycles n).hom z)

end Reindex

private abbrev selectMorphismCharts {X Y : Scheme.{u}} {j : X ⟶ Y}
    {K : X.OrderedAffineCover} {J : Y.OrderedAffineCover} (F : MorphismCover j K J)
    {κ : Type u} [Fintype κ] [LinearOrder κ] (r : κ → F.cover.ι)
    (h : ⨆ i, F.cover.U (r i) = ⊤) : MorphismCover j K J where
  cover := ⟨κ, F.cover.U ∘ r, fun i => F.cover.isAffineOpen (r i), h⟩
  source := ⟨F.source.index ∘ r, fun i => F.source.le_open (r i)⟩
  target := F.target ∘ r
  le_preimage i := F.le_preimage (r i)

private theorem pureInvariantDerivation_unique
    {k R' R : Type u} [Field k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    (j : X ⟶ X) {O : X.left.Opens × X.left.Opens} (P : AffinePair j.left O)
    {a v i d d'} (hd : IsPureInvariantDerivation π ρ X j P a v i d)
    (hd' : IsPureInvariantDerivation π ρ X j P a v i d') : d = d' := by
  unfold IsPureInvariantDerivation at hd hd'
  obtain ⟨h, c, hc, hV, hd⟩ := hd
  obtain ⟨h', c', hc', hV', hd'⟩ := hd'
  have he : c = c' := by
    apply AddEquiv.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul s i => exact (hc s i).trans (hc' s i).symm
    | add s t hs ht =>
      exact (c.map_add' s t).trans ((congrArg₂ (· + ·) hs ht).trans (c'.map_add' s t).symm)
  subst c'
  letI := Scheme.TwoAffineOpenCover.algebraOfHom (X.hom ≫ σ[(π : R' →+* R)]) P.source
  letI := Scheme.TwoAffineOpenCover.algebraOfHom (X.hom ≫ σ[(π : R' →+* R)]) P.target
  apply Subtype.ext
  apply LinearMap.ext
  intro s
  exact c.injective ((hd s).trans (hd' s).symm)

set_option maxHeartbeats 400000 in
private theorem defectCoordinates_selectCharts_pure
    {k R' R : Type u} [Field k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    {K : X.left.OrderedAffineCover} (coord : InvariantDefectCoordinates π ρ X K)
    (j : X ⟶ X) (F : MorphismCover j.left K K) {κ : Type u} [Fintype κ] [LinearOrder κ]
    (r : κ → F.cover.ι) (h : ⨆ i, F.cover.U (r i) = ⊤) :
    let F' := selectMorphismCharts F r h
    let B := derivationsAlongPresheaf (p := X.hom ≫ σ[(π : R' →+* R)])
      (q := X.hom ≫ σ[(π : R' →+* R)]) j.left (RingHom.ker (π : R' →+* R))
    let X₀ := BC[ρ].obj X
    let φ : X₀.left ⟶ X.left := pullback.fst X.hom σ[(ρ : R →+* k)]
    letI : IsAffineHom φ := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback X.hom σ[(ρ : R →+* k)]).flip
      (isAffineHom_of_isAffine σ[(ρ : R →+* k)])
    let J := F.cover.affinePullback φ
    let J' := F'.cover.affinePullback φ
    let C := structureCech X₀ J
    let C' := structureCech X₀ J'
    let M := CM[X.hom; (π : R' →+* R); j.left; F]
    let M' := CM[X.hom; (π : R' →+* R); j.left; F']
    let G₀ := @GoodReductionJacobian.relativeGroupLawOfGrpObj k _ _ X₀.hom
      (Functor.grpObjObj (F := BC[ρ]) (G := X))
    let T : M ⟶ M' := tupleReindex F.opens B r
    let Q : C ⟶ C' := tupleReindex J.U (structureSections X₀) r
    ∀ (w : C.cycles 1) (v : AbelianDeformPolarisation.Lie X₀ G₀)
      (i : RingHom.ker (π : R' →+* R)),
      coord.equiv j F' J' ((HomologicalComplex.homologyMap T 1).hom
        ((coord.equiv j F J).symm ((((C.homologyπ 1).hom w) ⊗ₜ[k] v) ⊗ₜ[k] i))) =
      ((((C'.homologyπ 1).hom ((HomologicalComplex.cyclesMap Q 1).hom w)) ⊗ₜ[k] v) ⊗ₜ[k] i) := by
  intro F' B X₀ φ J J' C C' M M' G₀ T Q w v i
  haveI : IsAffineHom φ := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback X.hom σ[(ρ : R →+* k)]).flip
    (isAffineHom_of_isAffine σ[(ρ : R →+* k)])
  let w' : C'.cycles 1 := (HomologicalComplex.cyclesMap Q 1).hom w
  obtain ⟨z, hz, hp⟩ := coord.pure_cycle j F w v i
  obtain ⟨z', hz', hp'⟩ := coord.pure_cycle j F' w' v i
  have hcycles : (HomologicalComplex.cyclesMap T 1).hom z = z' := by
    apply (ModuleCat.mono_iff_injective (M'.iCycles 1)).mp inferInstance
    apply (cochain_projections_bijective F'.opens B 1).1
    funext s
    refine (tupleReindex_cycles_component F.opens B r 1 s z).trans ?_
    apply Subtype.ext
    funext P
    let P₁ : AffinePair j.left (inter F.opens (r ∘ s)) := P
    let P₂ : AffinePair j.left (inter F'.opens s) := P
    have pure₁ := hp (r ∘ s)
    have pure₂ := hp' s
    obtain ⟨hU, hPure⟩ := pure₁ P₁
    obtain ⟨hU', hPure'⟩ := pure₂ P₂
    have hw := tupleReindex_cycles_component J.U (structureSections X₀) r 1 s w
    change (cechπ J'.U (structureSections X₀) 1 s).hom ((C'.iCycles 1).hom w') =
      (cechπ J.U (structureSections X₀) 1 (r ∘ s)).hom ((C.iCycles 1).hom w) at hw
    rw [hw] at hPure'
    exact pureInvariantDerivation_unique π ρ X j P hPure hPure'
  have hz₀ : (coord.equiv j F J).symm
      ((((C.homologyπ 1).hom w) ⊗ₜ[k] v) ⊗ₜ[k] i) = (M.homologyπ 1).hom z :=
    (congrArg (coord.equiv j F J).symm hz).symm.trans
      (AddEquiv.symm_apply_apply (coord.equiv j F J) _)
  rw [hz₀]
  rw [show (HomologicalComplex.homologyMap T 1).hom ((M.homologyπ 1).hom z) =
    (M'.homologyπ 1).hom z' from
      (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality T 1) z).trans
        (congrArg (M'.homologyπ 1).hom hcycles)]
  exact hz'

set_option maxHeartbeats 400000 in
private theorem defectCoordinates_eq_at_cover
    {k R' R : Type u} [Field k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X] [IsSeparated X.hom]
    {K : X.left.OrderedAffineCover} (coord : InvariantDefectCoordinates π ρ X K)
    (j : X ⟶ X) (F F' : MorphismCover j.left K K)
    {J K₀ : (BC[ρ].obj X).left.OrderedAffineCover}
    (x : (CM[X.hom; (π : R' →+* R); j.left; F]).homology 1)
    (x' : (CM[X.hom; (π : R' →+* R); j.left; F']).homology 1)
    (hJ : coord.equiv j F' J x' = coord.equiv j F J x) :
    coord.equiv j F' K₀ x' = coord.equiv j F K₀ x := by
  let X₀ := BC[ρ].obj X
  haveI : IsSeparated X₀.hom := by
    change IsSeparated (pullback.snd X.hom σ[(ρ : R →+* k)])
    exact MorphismProperty.of_isPullback (P := @IsSeparated)
      (IsPullback.of_hasPullback X.hom σ[(ρ : R →+* k)]) inferInstance
  let id₀ : X₀ ⟶ X₀ := 𝟙 X₀
  obtain ⟨D⟩ := nonempty_morphismCover id₀.left J K₀
  let R₁ := cechPullbackOfCharts id₀ J D.cover D.source.index fun i => by
    change D.cover.U i ≤ (𝟙 X₀.left) ⁻¹ᵁ J.U (D.source.index i)
    exact (D.source.le_open i).trans (le_of_eq (Scheme.Hom.id_preimage _).symm)
  let R₂ := cechPullbackOfCharts id₀ K₀ D.cover D.target D.le_preimage
  have hD : coord.equiv j F' D.cover x' = coord.equiv j F D.cover x :=
    (coord.refine_coherent j F' R₁ x').trans
      ((congrArg (fun y => TensorProduct.map (TensorProduct.map (R₁.onH 1) LinearMap.id)
        LinearMap.id y) hJ).trans (coord.refine_coherent j F R₁ x).symm)
  have hK :=
    (coord.refine_coherent j F' R₂ x').symm.trans (hD.trans (coord.refine_coherent j F R₂ x))
  let e := LinearEquiv.ofBijective (R₂.onH 1)
    (structureCech_affineRefinement_bijective X₀ R₂ 1 Nat.one_pos)
  exact (TensorProduct.congr (TensorProduct.congr e (LinearEquiv.refl k _))
    (LinearEquiv.refl k _)).injective hK

set_option maxHeartbeats 400000 in
private theorem defectCoordinates_selectCharts
    {k R' R : Type u} [Field k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X] [IsSeparated X.hom]
    {K : X.left.OrderedAffineCover} (coord : InvariantDefectCoordinates π ρ X K)
    (K₀ : (BC[ρ].obj X).left.OrderedAffineCover) (j : X ⟶ X)
    (F : MorphismCover j.left K K) {κ : Type u} [Fintype κ] [LinearOrder κ]
    (r : κ → F.cover.ι) (h : ⨆ i, F.cover.U (r i) = ⊤) :
    let F' := selectMorphismCharts F r h
    let B := derivationsAlongPresheaf (p := X.hom ≫ σ[(π : R' →+* R)])
      (q := X.hom ≫ σ[(π : R' →+* R)]) j.left (RingHom.ker (π : R' →+* R))
    ∀ x : (CM[X.hom; (π : R' →+* R); j.left; F]).homology 1,
      coord.equiv j F' K₀ ((HomologicalComplex.homologyMap (tupleReindex F.opens B r) 1).hom x) =
        coord.equiv j F K₀ x := by
  intro F' B x
  let X₀ := BC[ρ].obj X
  let φ : X₀.left ⟶ X.left := pullback.fst X.hom σ[(ρ : R →+* k)]
  letI : IsAffineHom φ := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback X.hom σ[(ρ : R →+* k)]).flip
    (isAffineHom_of_isAffine σ[(ρ : R →+* k)])
  let J := F.cover.affinePullback φ
  let J' := F'.cover.affinePullback φ
  let C := structureCech X₀ J
  let C' := structureCech X₀ J'
  let M := CM[X.hom; (π : R' →+* R); j.left; F]
  let M' := CM[X.hom; (π : R' →+* R); j.left; F']
  let T : M ⟶ M' := tupleReindex F.opens B r
  let Q : CechPullback (𝟙 X₀) J J' :=
    { chart := r
      mapsTo := fun i => by
        change J.U (r i) ≤ (𝟙 X₀.left) ⁻¹ᵁ J.U (r i)
        rw [Scheme.Hom.id_preimage]
      tupleMapsTo := fun n s => by
        change inter J.U (r ∘ s) ≤ (𝟙 X₀.left) ⁻¹ᵁ inter J.U (r ∘ s)
        rw [Scheme.Hom.id_preimage]
      cochain := tupleReindex J.U (structureSections X₀) r
      component_apply := fun n s a => by
        change (cechπ (J.U ∘ r) (structureSections X₀) n s).hom
            (((tupleReindex J.U (structureSections X₀) r).f n).hom a) = _
        rw [tupleReindex_component J.U (structureSections X₀) r n s a]
        have hid (W : X₀.left.Opens) (f : Opposite.op W ⟶ Opposite.op W) :
            X₀.left.presheaf.map f = 𝟙 _ := by
          rw [show f = 𝟙 _ from rfl, X₀.left.presheaf.map_id]
        simp only [Over.id_left, Scheme.Hom.appLE, Scheme.Hom.id_app]
        erw [hid]
        rfl }
  have hj' (y : M.homology 1) :
      coord.equiv j F' J' ((HomologicalComplex.homologyMap T 1).hom y) =
        TensorProduct.map (TensorProduct.map (Q.onH 1) LinearMap.id) LinearMap.id
          (coord.equiv j F J y) := by
    obtain ⟨t, rfl⟩ := (coord.equiv j F J).symm.surjective y
    rw [AddEquiv.apply_symm_apply]
    induction t using TensorProduct.inductionOn with
    | add t s ht hs => simp only [map_add, ht, hs]
    | tmul t i =>
      induction t using TensorProduct.inductionOn with
      | add t s ht hs => simp only [TensorProduct.add_tmul, map_add, ht, hs]
      | tmul w v =>
        obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ 1)).mp inferInstance w
        refine (defectCoordinates_selectCharts_pure π ρ X coord j F r h w v i).trans ?_
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearMap.id_apply]
        exact congrArg (fun a => (a ⊗ₜ[k] v) ⊗ₜ[k] i)
          (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality Q.cochain 1) w).symm
  have hJ' : coord.equiv j F' J' ((HomologicalComplex.homologyMap T 1).hom x) =
      coord.equiv j F J' x :=
    (hj' x).trans (coord.refine_coherent j F Q x).symm
  exact defectCoordinates_eq_at_cover π ρ X coord j F F' _ _ hJ'

set_option maxHeartbeats 400000 in
theorem invariant_degreeOne_defect_coord_indep_aux
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [IsLocalRing R'] [IsArtinianRing R'] [Algebra k R'] [Algebra k R]
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    {K : X.left.OrderedAffineCover} (K₀ : (BC[ρ].obj X).left.OrderedAffineCover)
    (coord : InvariantDefectCoordinates π ρ X K)
    (A : LiftAtlas (π : R' →+* R) X.hom K) (e : A.Transitions) (he : e.IsCocycle)
    (L : MarkedSmoothLift X.hom (π : R' →+* R)) (hL : e.Realizes L)
    (j : X ⟶ X) (F F' : MorphismCover j.left K K) :
    let M := CM[X.hom; (π : R' →+* R); j.left; F]
    let M' := CM[X.hom; (π : R' →+* R); j.left; F']
    ∀ (m : LocalMaps j.left F A A) (z : M.cycles 1)
      (m' : LocalMaps j.left F' A A) (z' : M'.cycles 1),
      m.RepresentsDefect e e ((M.iCycles 1).hom z) →
      m'.RepresentsDefect e e ((M'.iCycles 1).hom z') →
      coord.equiv j F K₀ ((M.homologyπ 1).hom z) =
        coord.equiv j F' K₀ ((M'.homologyπ 1).hom z') := by
  intro M M' m z m' z' hz hz'
  have hLe : RingHom.ker (π : R' →+* R) ≤ RingHom.ker (ρ.comp π : R' →+* k) := by
    intro x hx
    change ρ (π x) = 0
    rw [show π x = 0 from hx, map_zero]
  have hI := le_bot_iff.mp ((Ideal.mul_mono_right hLe).trans hsmall.le)
  let U := disjointMorphismCover F F'
  let N := CM[X.hom; (π : R' →+* R); j.left; U]
  let B := derivationsAlongPresheaf (p := X.hom ≫ σ[(π : R' →+* R)])
    (q := X.hom ≫ σ[(π : R' →+* R)]) j.left (RingHom.ker (π : R' →+* R))
  have ob (V : MorphismCover j.left K K) :=
    morphism_lift_obstruction_eq_zero_iff (π : R' →+* R) hπ hI X.hom X.hom j.left
      (Over.w j) V A A e e he he L L hL hL
  obtain ⟨⟨a⟩, _, ha, _⟩ := ob U
  obtain ⟨w, hw⟩ := (ha a).1
  have compare {κ : Type u} [Fintype κ] [LinearOrder κ] (r : κ → U.cover.ι)
      (htop : ⨆ i, U.cover.U (r i) = ⊤) :
      let V := selectMorphismCharts U r htop
      let N' := CM[X.hom; (π : R' →+* R); j.left; V]
      ∀ (b : LocalMaps j.left V A A) (y : N'.cycles 1),
        b.RepresentsDefect e e ((N'.iCycles 1).hom y) →
        coord.equiv j V K₀ ((N'.homologyπ 1).hom y) = coord.equiv j U K₀ ((N.homologyπ 1).hom w) := by
    intro V N' b y hy
    let a' : LocalMaps j.left V A A :=
      { app := fun i => a.app (r i)
        overBase := fun i => a.overBase (r i)
        reduce := fun i => a.reduce (r i)
        restrict := fun i => a.restrict (r i) }
    let T : N ⟶ N' := tupleReindex U.opens B r
    let w' : N'.cycles 1 := (HomologicalComplex.cyclesMap T 1).hom w
    have hw' : a'.RepresentsDefect e e ((N'.iCycles 1).hom w') := by
      intro s P t
      dsimp only
      have hc : (cechπ V.opens B 1 s).hom ((N'.iCycles 1).hom w') =
          (cechπ U.opens B 1 (r ∘ s)).hom ((N.iCycles 1).hom w) :=
        tupleReindex_cycles_component U.opens B r 1 s w
      rw [hc]
      exact hw (r ∘ s) P t
    obtain ⟨_, o, ho, _⟩ := ob V
    have hclass := ((ho b).2 y hy).trans ((ho a').2 w' hw').symm
    rw [hclass, ← show _ = (N'.homologyπ 1).hom w' from
      ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality T 1) w]
    exact defectCoordinates_selectCharts π ρ X coord K₀ j U r htop ((N.homologyπ 1).hom w)
  have h₁ := compare Sum.inl F.cover.iSup_eq_top m z hz
  have h₂ := compare Sum.inr F'.cover.iSup_eq_top m' z' hz'
  exact h₁.trans h₂.symm

set_option maxHeartbeats 400000 in
theorem exists_markedLift_relativeGroupLaw_aux
    {k R' R : Type u} [Field k] [CommRing R'] [CommRing R]
    [IsLocalRing R'] [IsArtinianRing R'] [Algebra k R'] [Algebra k R]
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (L : MarkedSmoothLift X.hom (π : R' →+* R)) :
    let G := @GoodReductionJacobian.relativeGroupLawOfGrpObj R _ _ X.hom ‹GrpObj X›
    ∃ G' : GoodReductionJacobian.RelativeGroupLaw R' L.g,
      ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of R))
        (P Q : NeronModelInfra.SchemeHomOver t X.hom),
        (G.mul t P Q).1 ≫ L.reduction =
          (G'.mul (t ≫ σ[(π : R' →+* R)])
            ⟨P.1 ≫ L.reduction, by rw [Category.assoc, L.pullback.w, ← Category.assoc, P.2]⟩
            ⟨Q.1 ≫ L.reduction, by rw [Category.assoc, L.pullback.w, ← Category.assoc, Q.2]⟩).1 := by
  intro G
  have hResidue : Function.Surjective (ρ.comp π) :=
    fun a => ⟨algebraMap k R' a, by simp⟩
  have hMax : RingHom.ker (ρ.comp π : R' →+* k) = IsLocalRing.maximalIdeal R' :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hResidue)
  have hSmall : RingHom.ker (π : R' →+* R) * IsLocalRing.maximalIdeal R' = ⊥ := by
    rw [← hMax]
    exact hsmall
  have hLe : RingHom.ker (π : R' →+* R) ≤ IsLocalRing.maximalIdeal R' := by
    rw [← hMax]
    intro x hx
    change ρ (π x) = 0
    rw [show π x = 0 from hx, map_zero]
  have hSquare : RingHom.ker (π : R' →+* R) * RingHom.ker (π : R' →+* R) = ⊥ :=
    le_bot_iff.mp ((Ideal.mul_mono_right hLe).trans hSmall.le)
  have hNil : IsNilpotent (RingHom.ker (π : R' →+* R)) :=
    ⟨2, by rw [Ideal.zero_eq_bot, sq, hSquare]⟩
  let σ := σ[(π : R' →+* R)]
  haveI : IsClosedImmersion σ := IsClosedImmersion.spec_of_surjective _ hπ
  have hRadical : RingHom.ker (π : R' →+* R) ≤ nilradical R' := by
    intro x hx
    refine ⟨2, ?_⟩
    rw [pow_two]
    exact Ideal.mem_bot.mp (hSquare ▸ Ideal.mul_mem_mul hx hx)
  haveI : Surjective σ := ⟨(PrimeSpectrum.isHomeomorph_comap (π : R' →+* R)
    (fun a => ⟨1, Nat.one_pos, by rw [pow_one]; exact RingHom.mem_range.mpr (hπ a)⟩)
    hRadical).surjective⟩
  haveI : Smooth L.g := L.smooth
  have hProper : IsProper L.g :=
    (isClosedImmersion_and_surjective_and_isProper_of_isPullback_of_surjective σ L.pullback).2.2.2.2
      inferInstance inferInstance
  have hComm : G.IsCommutative := by
    intro S t P Q
    let P' : Over.mk t ⟶ X := Over.homMk P.1 P.2
    let Q' : Over.mk t ⟶ X := Over.homMk Q.1 Q.2
    letI : IsMulCommutative (Over.mk t ⟶ X) :=
      (isCommMonObj_iff_isMulCommutative X).mp ‹IsCommMonObj X› (Over.mk t)
    apply Subtype.ext
    change (P' * Q').left = (Q' * P').left
    exact congrArg (fun f : Over.mk t ⟶ X => f.left) (mul_comm P' Q')
  have hBundle : GoodReductionJacobian.AbelianSchemePropertyBundle R X.hom := by
    refine ⟨inferInstance, inferInstance, ?_, ⟨G⟩⟩
    intro s
    change _root_.IsConnected (X.hom ⁻¹' {s})
    rw [← X.hom.range_fiberι s]
    exact isConnected_range (X.hom.fiberι s).continuous
  obtain ⟨G', _, _, hMul⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_isCommutative_comp_eq_mul_of_smallExtension
      R' R π hπ hNil hSmall X.hom G hComm hBundle L.g L.smooth hProper L.reduction L.pullback
  exact ⟨G', hMul⟩

open AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs (exists_affineOpenOver_unit)
open AbelianDeformUnpolarized.AbelianDeformClosedFibreProofs (preimageOrderedAffineCover)
open AbelianDeformUnpolarized.AbelianDeformTangentCoordinates
  (exists_closedFibre_derivationsAlongOn_tensorCoordinates)

-- transport proof terms were also extracted. It passes at 800000.
set_option maxHeartbeats 800000 in
private theorem invariant_degreeOne_defect_coord_mul_on_cover
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [IsLocalRing R'] [IsArtinianRing R'] [Algebra k R'] [Algebra k R]
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    {K : X.left.OrderedAffineCover} (K₀ : (BC[ρ].obj X).left.OrderedAffineCover)
    (coord : InvariantDefectCoordinates π ρ X K)
    (A : LiftAtlas (π : R' →+* R) X.hom K) (e : A.Transitions) (he : e.IsCocycle)
    (L : MarkedSmoothLift X.hom (π : R' →+* R)) (hL : e.Realizes L)
    (G' : GoodReductionJacobian.RelativeGroupLaw R' L.g)
    (hG' : ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of R))
        (P Q : NeronModelInfra.SchemeHomOver t X.hom),
        ((@GoodReductionJacobian.relativeGroupLawOfGrpObj R _ _ X.hom ‹GrpObj X›).mul
            t P Q).1 ≫ L.reduction =
          (G'.mul (t ≫ σ[(π : R' →+* R)])
            ⟨P.1 ≫ L.reduction, by rw [Category.assoc, L.pullback.w, ← Category.assoc, P.2]⟩
            ⟨Q.1 ≫ L.reduction, by rw [Category.assoc, L.pullback.w, ← Category.assoc, Q.2]⟩).1)
    (j l : X ⟶ X)
    (Jc : X.left.OrderedAffineCover) (source : Refinement Jc K)
    (tj tl tn : Jc.ι → K.ι)
    (hj : ∀ i, Jc.U i ≤ j.left ⁻¹ᵁ K.U (tj i))
    (hl : ∀ i, Jc.U i ≤ l.left ⁻¹ᵁ K.U (tl i))
    (hn : ∀ i, Jc.U i ≤ (j * l).left ⁻¹ᵁ K.U (tn i)) :
    ∃ (F : MorphismCover j.left K K) (F' : MorphismCover l.left K K)
      (F'' : MorphismCover (j * l).left K K)
      (m : LocalMaps j.left F A A) (m' : LocalMaps l.left F' A A)
      (m'' : LocalMaps (j * l).left F'' A A)
      (z : (CM[X.hom; (π : R' →+* R); j.left; F]).cycles 1)
      (z' : (CM[X.hom; (π : R' →+* R); l.left; F']).cycles 1)
      (z'' : (CM[X.hom; (π : R' →+* R); (j * l).left; F'']).cycles 1),
      m.RepresentsDefect e e (((CM[X.hom; (π : R' →+* R); j.left; F]).iCycles 1).hom z) ∧
      m'.RepresentsDefect e e (((CM[X.hom; (π : R' →+* R); l.left; F']).iCycles 1).hom z') ∧
      m''.RepresentsDefect e e
        (((CM[X.hom; (π : R' →+* R); (j * l).left; F'']).iCycles 1).hom z'') ∧
      coord.equiv (j * l) F'' K₀
          (((CM[X.hom; (π : R' →+* R); (j * l).left; F'']).homologyπ 1).hom z'') =
        coord.equiv j F K₀ (((CM[X.hom; (π : R' →+* R); j.left; F]).homologyπ 1).hom z) +
          coord.equiv l F' K₀ (((CM[X.hom; (π : R' →+* R); l.left; F']).homologyπ 1).hom z') := by
  classical
  have hKer : RingHom.ker (π : R' →+* R) ≤ RingHom.ker (ρ.comp π : R' →+* k) := by
    intro x hx
    change ρ (π x) = 0
    rw [show π x = 0 from hx, map_zero]
  have hI : RingHom.ker (π : R' →+* R) * RingHom.ker (π : R' →+* R) = ⊥ :=
    le_bot_iff.mp ((Ideal.mul_mono_right hKer).trans hsmall.le)
  let F := sharedMorphismCover j.left Jc source tj hj
  let F' := sharedMorphismCover l.left Jc source tl hl
  let F'' := sharedMorphismCover (j * l).left Jc source tn hn
  refine ⟨F, F', F'', ?_⟩
  let W := Jc.U
  let B (i : Jc.ι) := A.chart (source.index i)
  let S (i : Jc.ι) := (B i).liftOpen ⟨W i, source.le_open i⟩
  let T (t : K.ι) := (A.chart t).liftOpen ⟨K.U t, le_rfl⟩
  let g (i : Jc.ι) := (S i).ι ≫ (B i).lift.g
  let r (i : Jc.ι) := reduceOpen (B i) (source.le_open i)
  have liftChart (n : X ⟶ X) (t : Jc.ι → K.ι)
      (ht : ∀ i, W i ≤ n.left ⁻¹ᵁ K.U (t i)) (i : Jc.ι) :
      ∃ a : (S i : Scheme.{u}) ⟶ (T (t i) : Scheme.{u}),
        a ≫ (T (t i)).ι ≫ (A.chart (t i)).lift.g = g i ∧
        r i ≫ a = mapBetweenOpens n.left (ht i) ≫ reduceOpen (A.chart (t i)) le_rfl :=
    existsLiftedChartMap (show n.left ≫ (X.hom ≫ σ[(π : R' →+* R)]) =
      X.hom ≫ σ[(π : R' →+* R)] by rw [← Category.assoc, Over.w])
      (B i) (A.chart (t i)) (source.le_open i) (ht i)
      (A.idealSections (source.index i) (W i) (source.le_open i) (Jc.isAffineOpen i))
  choose a ha har using liftChart j tj hj
  choose b hb hbr using liftChart l tl hl
  obtain ⟨ιL, hOpen, hBase, hRed, hTransition⟩ := hL
  haveI (t : K.ι) : IsOpenImmersion (ιL t) := hOpen t
  let intoLift (t : K.ι) : (T t : Scheme.{u}) ⟶ L.Y := (T t).ι ≫ ιL t
  have intoBase (t : K.ι) : intoLift t ≫ L.g = (T t).ι ≫ (A.chart t).lift.g := by
    change ((T t).ι ≫ ιL t) ≫ L.g = _
    rw [Category.assoc, hBase t]
  have intoRed (t : K.ι) : reduceOpen (A.chart t) le_rfl ≫ intoLift t =
      (K.U t).ι ≫ L.reduction :=
    reduceOpen_realization_comp (A.chart t) (ιL t) (hRed t) le_rfl
  let p (i : Jc.ι) : NeronModelInfra.SchemeHomOver (g i) L.g :=
    ⟨a i ≫ intoLift (tj i), by rw [Category.assoc, intoBase, ha i]⟩
  let q (i : Jc.ι) : NeronModelInfra.SchemeHomOver (g i) L.g :=
    ⟨b i ≫ intoLift (tl i), by rw [Category.assoc, intoBase, hb i]⟩
  have liftProduct (i : Jc.ι) :
      ∃ c : (S i : Scheme.{u}) ⟶ (T (tn i) : Scheme.{u}),
        c ≫ (T (tn i)).ι ≫ (A.chart (tn i)).lift.g = g i ∧
        r i ≫ c = mapBetweenOpens (j * l).left (hn i) ≫ reduceOpen (A.chart (tn i)) le_rfl ∧
        c ≫ (T (tn i)).ι ≫ ιL (tn i) = (G'.mul (g i) (p i) (q i)).1 := by
    have hp : r i ≫ (p i).1 = ((W i).ι ≫ j.left) ≫ L.reduction := by
      change r i ≫ a i ≫ intoLift (tj i) = _
      rw [← Category.assoc, har i, Category.assoc, intoRed, ← Category.assoc, mapBetweenOpens_ι]
    have hq : r i ≫ (q i).1 = ((W i).ι ≫ l.left) ≫ L.reduction := by
      change r i ≫ b i ≫ intoLift (tl i) = _
      rw [← Category.assoc, hbr i, Category.assoc, intoRed, ← Category.assoc, mapBetweenOpens_ι]
    exact exists_product_chart_lift hπ hI X A L G' hG' j l (W := W i)
      (s := source.index i) (t := tn i) (source.le_open i) (hn i)
      (ιL (tn i)) (hBase (tn i)) (hRed (tn i)) (p i) (q i) hp hq
  choose c hc hcr hcProduct using liftProduct
  have cycleJ := exists_multiplication_defect_cycle (π : R' →+* R) X A e he j F
    (localMapsOfLiftedChartMaps hπ hI F A A a ha har)
  have cycleL := exists_multiplication_defect_cycle (π : R' →+* R) X A e he l F'
    (localMapsOfLiftedChartMaps hπ hI F' A A b hb hbr)
  have cycleProduct := exists_multiplication_defect_cycle (π : R' →+* R) X A e he (j * l) F''
    (localMapsOfLiftedChartMaps hπ hI F'' A A c hc hcr)
  let z := cycleJ.choose_spec.choose
  let z' := cycleL.choose_spec.choose
  let z'' := cycleProduct.choose_spec.choose
  have hz := cycleJ.choose_spec.choose_spec.2
  have hz' := cycleL.choose_spec.choose_spec.2
  have hz'' := cycleProduct.choose_spec.choose_spec.2
  refine ⟨cycleJ.choose, cycleL.choose, cycleProduct.choose, z, z', z'',
    cycleJ.choose_spec.choose_spec.1, cycleL.choose_spec.choose_spec.1,
    cycleProduct.choose_spec.choose_spec.1, ?_⟩
  have transition (i t : K.ι) (V : X.left.Opens) (hi : V ≤ K.U i) (ht : V ≤ K.U t) :
      let U' := (A.chart i).liftOpen ⟨V, hi⟩
      let V' := (A.chart t).liftOpen ⟨V, ht⟩
      ∃ δ : (U' : Scheme.{u}) ≅ (V' : Scheme.{u}),
        δ.hom ≫ V'.ι ≫ ιL t = U'.ι ≫ ιL i ∧ openApp δ.hom = (e.app i t V hi ht).hom := by
    obtain ⟨h, hApp⟩ := hTransition i t V hi ht
    exact exists_realized_overlap_iso (ιL i) (ιL t) _ _ h _ hApp
  let X₀ := BC[ρ].obj X
  let φ : X₀.left ⟶ X.left := pullback.fst X.hom σ[(ρ : R →+* k)]
  haveI : IsClosedImmersion σ[(π : R' →+* R)] := IsClosedImmersion.spec_of_surjective _ hπ
  have hφ : IsPullback φ X₀.hom (X.hom ≫ σ[(π : R' →+* R)]) σ[(ρ.comp π : R' →+* k)] := by
    rw [show σ[(ρ.comp π : R' →+* k)] = σ[(ρ : R →+* k)] ≫ σ[(π : R' →+* R)] from
      Spec.map_comp (CommRingCat.ofHom (π : R' →+* R)) (CommRingCat.ofHom (ρ : R →+* k))]
    exact HodgeLean.Foundations.BundleThom.i1_isPullback_postcompose_mono
      (IsPullback.of_hasPullback X.hom σ[(ρ : R →+* k)]) _
  let I := RingHom.ker (π : R' →+* R)
  let ρ' := ρ.comp π
  let pBase := X.hom ≫ σ[(π : R' →+* R)]
  letI : GrpObj X₀ := Functor.grpObjObj (F := BC[ρ]) (G := X)
  letI : IsCommMonObj X₀ := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
  let G₀ : CommGrp (Over (Spec (CommRingCat.of k))) := { X := X₀ }
  haveI : IsAffineHom φ := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback X.hom σ[(ρ : R →+* k)]).flip
    (isAffineHom_of_isAffine σ[(ρ : R →+* k)])
  haveI : IsSeparated X₀.hom :=
    inferInstanceAs (IsSeparated (pullback.snd X.hom σ[(ρ : R →+* k)]))
  haveI : X.left.IsSeparated := ⟨by
    rw [← terminal.comp_from X.hom]
    infer_instance⟩
  haveI : X₀.left.IsSeparated := ⟨by
    rw [← terminal.comp_from X₀.hom]
    infer_instance⟩
  haveI : LocallyOfFiniteType X₀.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom σ[(ρ : R →+* k)]))
  have hAffine (V : X.left.Opens) (hV : IsAffineOpen V) : IsAffineOpen (φ ⁻¹ᵁ V) := hV.preimage φ
  have hBaseMap (n : X ⟶ X) : n.left ≫ pBase = pBase := by
    dsimp only [pBase]
    rw [← Category.assoc, Over.w]
  have hFibreMap (n : X ⟶ X) : (BC[ρ].map n).left ≫ φ = φ ≫ n.left := by
    let f := σ[(ρ : R →+* k)]
    have h : (φ ≫ n.left) ≫ X.hom = pullback.snd X.hom f ≫ f :=
      (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) n.w).trans pullback.condition)
    exact pullback.lift_fst (φ ≫ n.left) (pullback.snd X.hom f) h
  obtain ⟨U, hU, ε, hunit⟩ := exists_affineOpenOver_unit G₀
  letI := Scheme.TwoAffineOpenCover.algebraOfHom X₀.hom U
  haveI : Algebra.FiniteType k Γ(X₀.left, U) :=
    (X₀.hom.finiteType_appLE (isAffineOpen_top _) hU le_top).comp
      (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
        (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.surjective)
  obtain ⟨coordinates⟩ := AbelianDeformUnpolarized.exists_augmentation_derivation_tensorCoordinates
    (I := I) ε
  have along (n : X ⟶ X) :=
    exists_closedFibre_derivationsAlongOn_tensorCoordinates ρ' I hsmall G₀ pBase φ hφ n.left
      (hBaseMap n) (BC[ρ].map n) (hFibreMap n) hU ε hunit coordinates
  choose eAlong heAlong using along
  refine product_coordinate_add_of_cochains π ρ X K₀ coord j l Jc source tj tl tn hj hl hn
    z z' z'' hAffine hU ε hunit coordinates eAlong heAlong hφ hsmall ?_
  apply coefficient_cech_ext (ρ' : R' →+* k) coordinates.coefficients
    (preimageOrderedAffineCover φ hAffine Jc) 1
  intro s
  exact product_cochain_chart_component π ρ hπ hI X A e L G' hG' ιL hOpen hRed transition
    j l Jc source tj tl tn hj hl hn a ha har b hb hbr c hc hcr p q (fun _ => rfl) (fun _ => rfl)
    hcProduct z z' z'' hz hz' hz'' hAffine hU ε hunit coordinates eAlong heAlong hφ hsmall s

set_option maxHeartbeats 400000 in
theorem invariant_degreeOne_defect_coord_mul_aux
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [IsLocalRing R'] [IsArtinianRing R'] [Algebra k R'] [Algebra k R]
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    {K : X.left.OrderedAffineCover} (K₀ : (BC[ρ].obj X).left.OrderedAffineCover)
    (coord : InvariantDefectCoordinates π ρ X K)
    (A : LiftAtlas (π : R' →+* R) X.hom K) (e : A.Transitions) (he : e.IsCocycle)
    (L : MarkedSmoothLift X.hom (π : R' →+* R)) (hL : e.Realizes L)
    (G' : GoodReductionJacobian.RelativeGroupLaw R' L.g)
    (hG' : ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of R))
        (P Q : NeronModelInfra.SchemeHomOver t X.hom),
        ((@GoodReductionJacobian.relativeGroupLawOfGrpObj R _ _ X.hom ‹GrpObj X›).mul
            t P Q).1 ≫ L.reduction =
          (G'.mul (t ≫ σ[(π : R' →+* R)])
            ⟨P.1 ≫ L.reduction, by rw [Category.assoc, L.pullback.w, ← Category.assoc, P.2]⟩
            ⟨Q.1 ≫ L.reduction, by rw [Category.assoc, L.pullback.w, ← Category.assoc, Q.2]⟩).1)
    (j l : X ⟶ X) :
    ∃ (F : MorphismCover j.left K K) (F' : MorphismCover l.left K K)
      (F'' : MorphismCover (j * l).left K K)
      (m : LocalMaps j.left F A A) (m' : LocalMaps l.left F' A A)
      (m'' : LocalMaps (j * l).left F'' A A)
      (z : (CM[X.hom; (π : R' →+* R); j.left; F]).cycles 1)
      (z' : (CM[X.hom; (π : R' →+* R); l.left; F']).cycles 1)
      (z'' : (CM[X.hom; (π : R' →+* R); (j * l).left; F'']).cycles 1),
      m.RepresentsDefect e e (((CM[X.hom; (π : R' →+* R); j.left; F]).iCycles 1).hom z) ∧
      m'.RepresentsDefect e e (((CM[X.hom; (π : R' →+* R); l.left; F']).iCycles 1).hom z') ∧
      m''.RepresentsDefect e e
        (((CM[X.hom; (π : R' →+* R); (j * l).left; F'']).iCycles 1).hom z'') ∧
      coord.equiv (j * l) F'' K₀
          (((CM[X.hom; (π : R' →+* R); (j * l).left; F'']).homologyπ 1).hom z'') =
        coord.equiv j F K₀ (((CM[X.hom; (π : R' →+* R); j.left; F]).homologyπ 1).hom z) +
          coord.equiv l F' K₀ (((CM[X.hom; (π : R' →+* R); l.left; F']).homologyπ 1).hom z') := by
  exact (exists_product_morphism_refinement K j.left l.left (j * l).left).elim
    fun Jc ⟨source, tj, tl, tn, hj, hl, hn⟩ =>
      invariant_degreeOne_defect_coord_mul_on_cover π ρ hπ hsmall X K₀ coord A e he L hL G' hG'
        j l Jc source tj tl tn hj hl hn


#print axioms invariant_degreeOne_defect_coord_indep_aux
#print axioms exists_markedLift_relativeGroupLaw_aux
#print axioms invariant_degreeOne_defect_coord_mul_on_cover
#print axioms invariant_degreeOne_defect_coord_mul_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformGenerator
