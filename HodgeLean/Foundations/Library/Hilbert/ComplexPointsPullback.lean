module

public import HodgeLean.Foundations.Library.Hilbert.FlatFamilyFibreClassProps
public import HodgeLean.Foundations.ComplexPointGroup
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-! # Complex points of a fibre product of schemes

`complexPointsPullbackHomeomorph` gives `FlatFamilyFibreClassProps.ComplexPointsPullbackHomeomorph`:
for `f : X ⟶ S`, `g : Y ⟶ S` and `qS : S ⟶ Spec ℂ`, the complex points of `X ×_S Y` with the
analytic topology are the topological fibre product `X(ℂ) ×_{S(ℂ)} Y(ℂ)`, through the two
projections.

Route: the comparison `X ×_S Y ⟶ X ×_ℂ Y` is `pullback.mapDesc f g qS`, an immersion (Mathlib,
base change of the diagonal of `S`). An immersion is a closed immersion into an open subscheme
(`liftCoborder`, `coborderRange`), so on complex points it is a closed embedding
(`isEmbedding_map_of_closedImmersion`) followed by an open embedding (`isOpenEmbedding_map_open`).
Composed with the product homeomorphism `complexPointProdHomeomorph`, the pair of projections is a
topological embedding; its image is the fibre product by the universal property of the pullback.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

namespace HodgeLean.Foundations.Library.Hilbert.ComplexPointsPullback

variable {X Y S : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S) (qS : S ⟶ Spec (CommRingCat.of ℂ))

/-- The comparison morphism `X ×_S Y ⟶ X ×_ℂ Y` over `ℂ`, as the pair of the two projections.
Source: Mathlib `CategoryTheory.CartesianMonoidalCategory.lift` in `Over (Spec ℂ)`. -/
def toProd : Over.mk (pullback.snd f g ≫ g ≫ qS) ⟶ Over.mk (f ≫ qS) ⊗ Over.mk (g ≫ qS) :=
  lift (Over.homMk (pullback.fst f g) (FlatFamilyFibreClassProps.pullbackFst_over f g qS))
    (Over.homMk (pullback.snd f g) rfl)

/-- The underlying scheme morphism of `toProd` is `pullback.mapDesc f g qS`.
Source: Mathlib `Over.lift_left`, `pullback.hom_ext`. -/
theorem toProd_left : (toProd f g qS).left = pullback.mapDesc f g qS := by
  apply pullback.hom_ext
  · simp [toProd]
  · simp [toProd]

/-- `toProd` is an immersion.
Source: Mathlib `AlgebraicGeometry.IsImmersion` instance on `pullback.mapDesc`. -/
theorem isImmersion_toProd_left : IsImmersion (toProd f g qS).left := by
  rw [toProd_left]
  infer_instance

/-- The closed immersion part of `toProd`: into the open subscheme `coborderRange`.
Source: Mathlib `Scheme.Hom.liftCoborder`. -/
def toOpen :
    letI := isImmersion_toProd_left f g qS
    Over.mk (pullback.snd f g ≫ g ≫ qS) ⟶
      ComplexPoint.openScheme (Over.mk (f ≫ qS) ⊗ Over.mk (g ≫ qS))
        (toProd f g qS).left.coborderRange :=
  letI := isImmersion_toProd_left f g qS
  Over.homMk (toProd f g qS).left.liftCoborder
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (Over.mk (f ≫ qS) ⊗ Over.mk (g ≫ qS)).hom)
        (Scheme.Hom.liftCoborder_ι (toProd f g qS).left)).trans (Over.w (toProd f g qS))))

/-- `toOpen` followed by the open inclusion is `toProd`.
Source: Mathlib `Scheme.Hom.liftCoborder_ι`. -/
theorem toOpen_comp :
    letI := isImmersion_toProd_left f g qS
    toOpen f g qS ≫ ComplexPoint.openInclusion _ (toProd f g qS).left.coborderRange =
      toProd f g qS := by
  letI := isImmersion_toProd_left f g qS
  exact Over.OverMorphism.ext (Scheme.Hom.liftCoborder_ι (toProd f g qS).left)

/-- `toProd` is a topological embedding on complex points.
Source: upstream `ComplexPoint.isEmbedding_map_of_closedImmersion`,
`ComplexPoint.isOpenEmbedding_map_open` (HodgeConjecture at `2ead713`). -/
theorem isEmbedding_map_toProd : IsEmbedding (Point.map (toProd f g qS)) := by
  letI := isImmersion_toProd_left f g qS
  haveI : IsClosedImmersion (toOpen f g qS).left :=
    inferInstanceAs (IsClosedImmersion (toProd f g qS).left.liftCoborder)
  have h := (ComplexPoint.isOpenEmbedding_map_open _
    (toProd f g qS).left.coborderRange).isEmbedding.comp
      (ComplexPoint.isEmbedding_map_of_closedImmersion (toOpen f g qS))
  have he : Point.map (toProd f g qS) =
      Point.map (ComplexPoint.openInclusion _ (toProd f g qS).left.coborderRange) ∘
        Point.map (toOpen f g qS) := by
    funext z
    exact (congrArg (fun k ↦ Point.map k z) (toOpen_comp f g qS)).symm
  rw [he]
  exact h

/-- The pair of projections on complex points of `X ×_S Y`.
Source: upstream `Point.map`. -/
def pairMap (z : ComplexPoint (Over.mk (pullback.snd f g ≫ g ≫ qS))) :
    ComplexPoint (Over.mk (f ≫ qS)) × ComplexPoint (Over.mk (g ≫ qS)) :=
  (Point.map (Over.homMk (pullback.fst f g) (FlatFamilyFibreClassProps.pullbackFst_over f g qS) :
      Over.mk (pullback.snd f g ≫ g ≫ qS) ⟶ Over.mk (f ≫ qS)) z,
    Point.map (Over.homMk (pullback.snd f g) rfl :
      Over.mk (pullback.snd f g ≫ g ≫ qS) ⟶ Over.mk (g ≫ qS)) z)

/-- `pairMap` is the product comparison after `toProd`.
Source: `complexPointProdEquiv` (`Foundations/ComplexPointGroup.lean`); Mathlib `lift_fst`,
`lift_snd`. -/
theorem pairMap_eq (z : ComplexPoint (Over.mk (pullback.snd f g ≫ g ≫ qS))) :
    pairMap f g qS z =
      complexPointProdEquiv _ _ (Point.map (toProd f g qS) z) := by
  apply Prod.ext
  · change _ = Point.map (toProd f g qS ≫ fst _ _) z
    rw [toProd, lift_fst]
    rfl
  · change _ = Point.map (toProd f g qS ≫ snd _ _) z
    rw [toProd, lift_snd]
    rfl

/-- `pairMap` is a topological embedding.
Source: `isEmbedding_map_toProd`, `complexPointProdHomeomorph`. -/
theorem isEmbedding_pairMap : IsEmbedding (pairMap f g qS) := by
  have h := (complexPointProdHomeomorph (Over.mk (f ≫ qS)) (Over.mk (g ≫ qS))).isEmbedding.comp
    (isEmbedding_map_toProd f g qS)
  have he : pairMap f g qS =
      (complexPointProdHomeomorph (Over.mk (f ≫ qS)) (Over.mk (g ≫ qS))) ∘
        Point.map (toProd f g qS) := funext (pairMap_eq f g qS)
  rw [he]
  exact h

/-- The two components of `pairMap` agree over `S`.
Source: Mathlib `pullback.condition`. -/
theorem pairMap_mem (z : ComplexPoint (Over.mk (pullback.snd f g ≫ g ≫ qS))) :
    Point.map (Over.homMk f rfl : Over.mk (f ≫ qS) ⟶ Over.mk qS) (pairMap f g qS z).1 =
      Point.map (Over.homMk g rfl : Over.mk (g ≫ qS) ⟶ Over.mk qS) (pairMap f g qS z).2 := by
  apply Over.OverMorphism.ext
  simp only [pairMap, Point.map, Over.comp_left, Over.homMk_left, Category.assoc,
    pullback.condition]

/-- Every pair of complex points agreeing over `S` comes from a complex point of `X ×_S Y`.
Source: Mathlib `pullback.lift`. -/
theorem pairMap_surjective
    (xy : ComplexPoint (Over.mk (f ≫ qS)) × ComplexPoint (Over.mk (g ≫ qS)))
    (h : Point.map (Over.homMk f rfl : Over.mk (f ≫ qS) ⟶ Over.mk qS) xy.1 =
      Point.map (Over.homMk g rfl : Over.mk (g ≫ qS) ⟶ Over.mk qS) xy.2) :
    ∃ z, pairMap f g qS z = xy := by
  have hxy : xy.1.left ≫ f = xy.2.left ≫ g := congrArg CommaMorphism.left h
  have hw : pullback.lift xy.1.left xy.2.left hxy ≫ pullback.snd f g ≫ g ≫ qS =
      (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))).hom := by
    rw [pullback.lift_snd_assoc]
    exact Over.w xy.2
  refine ⟨Over.homMk (pullback.lift xy.1.left xy.2.left hxy) hw, ?_⟩
  apply Prod.ext
  · exact Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  · exact Over.OverMorphism.ext (pullback.lift_snd _ _ _)

end ComplexPointsPullback

/-- **Complex points of a fibre product.** For `f : X ⟶ S`, `g : Y ⟶ S` and `qS : S ⟶ Spec ℂ`,
the complex points of `X ×_S Y` with the analytic topology are homeomorphic to the topological
fibre product `X(ℂ) ×_{S(ℂ)} Y(ℂ)`, through the two projections.
Source: Mathlib `AlgebraicGeometry.IsImmersion` (`pullback.mapDesc` is an immersion); upstream
`ComplexPoint.isEmbedding_map_of_closedImmersion`, `ComplexPoint.isOpenEmbedding_map_open`
(HodgeConjecture at `2ead713`); `complexPointProdHomeomorph`; Serre, GAGA, Ann. Inst. Fourier 6
(1956), §2 (citation not checked against the text). -/
theorem complexPointsPullbackHomeomorph :
    FlatFamilyFibreClassProps.ComplexPointsPullbackHomeomorph := by
  intro X Y S f g qS
  let e : ComplexPoint (Over.mk (pullback.snd f g ≫ g ≫ qS)) →
      {xy : ComplexPoint (Over.mk (f ≫ qS)) × ComplexPoint (Over.mk (g ≫ qS)) //
        Point.map (Over.homMk f rfl : Over.mk (f ≫ qS) ⟶ Over.mk qS) xy.1 =
          Point.map (Over.homMk g rfl : Over.mk (g ≫ qS) ⟶ Over.mk qS) xy.2} :=
    fun z ↦ ⟨ComplexPointsPullback.pairMap f g qS z, ComplexPointsPullback.pairMap_mem f g qS z⟩
  have hemb := ComplexPointsPullback.isEmbedding_pairMap f g qS
  have hinj : Function.Injective e := fun z z' h ↦ hemb.injective (congrArg Subtype.val h)
  have hsurj : Function.Surjective e := by
    rintro ⟨xy, h⟩
    obtain ⟨z, hz⟩ := ComplexPointsPullback.pairMap_surjective f g qS xy h
    exact ⟨z, Subtype.ext hz⟩
  have hcont : Continuous e := hemb.continuous.subtype_mk _
  have hind : IsInducing e :=
    (IsEmbedding.of_comp (f := e) (g := Subtype.val) hcont continuous_subtype_val hemb).toIsInducing
  exact ⟨(Equiv.ofBijective e ⟨hinj, hsurj⟩).toHomeomorphOfIsInducing hind, fun z ↦ rfl⟩

end HodgeLean.Foundations.Library.Hilbert

#print axioms HodgeLean.Foundations.Library.Hilbert.complexPointsPullbackHomeomorph
