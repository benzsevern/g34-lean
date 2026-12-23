module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cLocusRealization
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cPointed

/-! # Canonical pointed U4c-2 re-marking in the normalized lattice transport
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Adapters HodgeLean.Foundations.Program
open HodgeLean.Topology.RationalSheafComparison (sheafPullback sheafPullback_comp sheafPullback_id)
open HodgeLean.Foundations.Library.Hilbert.FlatFamilyFibreClassProps (homeoHom)
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native

open G34HModFamilyIso G34PaperModuliU4cLocus G34PaperModuliU4cLocusLattice

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local macro "FixedMarkings" : term =>
  `(weilPeriodIntegralMarking 3 1 (by norm_num) (F).univ boundary_g34_universalFamily_fibres)

namespace G34PaperModuliU4cCanonical

private theorem compare_apply (m : B) (f : Λ →+ ℚ) :
    TopBetti.ingredients.compare m f.toIntLinearMap =
      (abelianPeriodEquiv ((F).univ m).X).symm (f.comp (FixedMarkings m).symm.toAddMonoidHom) := by
  apply (abelianPeriodEquiv ((F).univ m).X).injective
  rw [LinearEquiv.apply_symm_apply]
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨l, rfl⟩ := (FixedMarkings m).surjective x
  have h := TopBetti.ingredients_periods m f.toIntLinearMap l
  change abelianPeriodEquiv ((F).univ m).X _ (FixedMarkings m l) = f l at h
  exact h.trans (congrArg f ((FixedMarkings m).symm_apply_apply l)).symm

private theorem pullback_factor_at_origin {O S I T : Over (Spec (CommRingCat.of ℂ))}
    (a : ComplexPoint O ≃ₜ ComplexPoint S) (b : ComplexPoint S ≃ₜ ComplexPoint O)
    (φ : ComplexPoint S ≃ₜ ComplexPoint I) (β : ComplexPoint I ≃ₜ ComplexPoint T) (v : HQ T 1) :
    sheafPullback (homeoHom ((a.trans φ).trans β)) 1 v =
      sheafPullback (homeoHom (a.trans b)) 1
        (sheafPullback (homeoHom ((b.symm.trans φ).trans β)) 1 v) := by
  have h : homeoHom ((a.trans φ).trans β) =
      homeoHom (a.trans b) ≫ homeoHom ((b.symm.trans φ).trans β) := by
    apply TopCat.ext
    intro y
    change β (φ (a y)) = β (φ (b.symm (b (a y))))
    rw [b.symm_apply_apply]
  exact (congrArg (fun g ↦ sheafPullback g 1 v) h).trans (sheafPullback_comp _ _ 1 v)

set_option maxHeartbeats 400000 in
/-- A single marked rational pullback gives locally constant comparison, also after reading
the origin through the origin member of the realized family.
Source: G34 v1.5, §6 lem:locus l.354–360 (checked against source); the fixed period marking. -/
theorem markedComparison_of_constant_marking
    (M : Over (Spec (CommRingCat.of ℂ))) (relativeA : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (baseIso : (b1_complexFiber relativeA (q origin)).total ≅ ((F).univ origin).X)
    (φ : ∀ m, ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
      ComplexPoint (b1_complexFiber relativeA (q m)).total)
    (β : ∀ m, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    (a : (HQ ((F).univ origin).X 1) →ₗ[ℚ] (HQ ((F).univ origin).X 1)) (ha : ∀ m, transportedMarking M relativeA q baseIso φ m (β m) = a) :
    IsLocallyConstant (G34PaperModuliA2W.markedComparison M relativeA q β φ) := by
  let e := Point.isoMapHomeomorph baseIso
  let k : ComplexPoint ((F).univ origin).X ≃ₜ ComplexPoint ((F).univ origin).X :=
    (Point.isoMapHomeomorph (β origin).symm).trans e
  have hp (m : B) (f : Λ →+ ℚ) :
      sheafPullback (homeoHom (g34FibreTransport M relativeA q β φ m)) 1
          ((abelianPeriodEquiv ((F).univ m).X).symm (f.comp (FixedMarkings m).symm.toAddMonoidHom)) =
        sheafPullback (homeoHom k) 1 (a (TopBetti.ingredients.compare origin f.toIntLinearMap)) := by
    let t := (e.symm.trans (φ m)).trans (Point.isoMapHomeomorph (β m))
    let w := TopBetti.ingredients.compare origin f.toIntLinearMap
    let v := (abelianPeriodEquiv ((F).univ m).X).symm (f.comp (FixedMarkings m).symm.toAddMonoidHom)
    have hv : TopBetti.ingredients.compare m ((TopBetti.ingredients.compare origin).symm w) = v :=
      (congrArg (TopBetti.ingredients.compare m)
        ((TopBetti.ingredients.compare origin).symm_apply_apply f.toIntLinearMap)).trans
          (compare_apply m f)
    have h := LinearMap.congr_fun (ha m) w
    change sheafPullback (homeoHom t) 1
      (TopBetti.ingredients.compare m ((TopBetti.ingredients.compare origin).symm w)) = a w at h
    have hmark : sheafPullback (homeoHom t) 1 v = a w :=
      (congrArg (fun x : HQ ((F).univ m).X 1 ↦ sheafPullback (homeoHom t) 1 x) hv).symm.trans h
    have hfactor := pullback_factor_at_origin
      (Point.isoMapHomeomorph (β origin).symm) e (φ m) (Point.isoMapHomeomorph (β m)) v
    exact hfactor.trans (congrArg (fun x ↦ sheafPullback (homeoHom k) 1 x) hmark)
  have hev (m : B) (f : Λ →+ ℚ) (l : Λ) :
      G34PaperModuliA2W.markedComparison M relativeA q β φ m f l =
        abelianPeriodEquiv ((F).univ origin).X
          (sheafPullback (homeoHom k) 1 (a (TopBetti.ingredients.compare origin f.toIntLinearMap)))
          (FixedMarkings origin l) :=
    congrArg (fun x : HQ ((F).univ origin).X 1 ↦
      abelianPeriodEquiv ((F).univ origin).X x (FixedMarkings origin l)) (hp m f)
  apply IsLocallyConstant.of_constant
  intro m m'
  funext f l
  exact (hev m f l).trans (hev m' f l).symm
variable (M : Over (Spec (CommRingCat.of ℂ))) (relativeA : RelativeAbelianScheme M.left)
  (q : B → ComplexPoint M)
  (baseIso : (b1_complexFiber relativeA (q origin)).total ≅ ((F).univ origin).X)
  (φ : ∀ m : B, ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
    ComplexPoint (b1_complexFiber relativeA (q m)).total)

set_option maxHeartbeats 400000 in
private theorem transportedMarking_origin_eq_id (hφ : φ origin = Homeomorph.refl _) :
    transportedMarking M relativeA q baseIso φ origin baseIso = LinearMap.id := by
  apply LinearMap.ext
  intro v
  let e := Point.isoMapHomeomorph baseIso
  let c := TopBetti.ingredients.compare origin
  let g := fun u : ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
      ComplexPoint (b1_complexFiber relativeA (q origin)).total ↦
    homeoHom ((e.symm.trans u).trans e)
  have ht₀ : g (Homeomorph.refl _) = 𝟙 _ := by
    apply TopCat.ext
    intro x
    change e (e.symm x) = x
    exact e.apply_symm_apply x
  have ht : g (φ origin) = 𝟙 _ := (congrArg g hφ).trans ht₀
  have hv : c (c.symm v) = v := c.apply_symm_apply v
  exact (congrArg₂ (fun f (x : HQ ((F).univ origin).X 1) ↦ sheafPullback f 1 x) ht hv).trans
    (sheafPullback_id _ 1 v)

set_option maxHeartbeats 400000 in
private theorem markedComparison_eq_transportedMarking
    (β : ∀ m, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    (hβ : β origin = baseIso) (m : B) (f : Λ →+ ℚ) (l : Λ) :
    G34PaperModuliA2W.markedComparison M relativeA q β φ m f l =
      abelianPeriodEquiv ((F).univ origin).X
        (transportedMarking M relativeA q baseIso φ m (β m)
          (TopBetti.ingredients.compare origin f.toIntLinearMap)) (FixedMarkings origin l) := by
  let c := TopBetti.ingredients.compare origin
  let v := (abelianPeriodEquiv ((F).univ m).X).symm (f.comp (FixedMarkings m).symm.toAddMonoidHom)
  have hp :
      transportedMarking M relativeA q baseIso φ m (β m) (c f.toIntLinearMap) =
        sheafPullback (homeoHom (g34FibreTransport M relativeA q β φ m)) 1 v := by
    let g := fun a : (b1_complexFiber relativeA (q origin)).total ≅ ((F).univ origin).X ↦
      homeoHom (((Point.isoMapHomeomorph a).symm.trans (φ m)).trans (Point.isoMapHomeomorph (β m)))
    have ht : g baseIso = homeoHom (g34FibreTransport M relativeA q β φ m) := congrArg g hβ.symm
    have hf : c.symm (c f.toIntLinearMap) = f.toIntLinearMap := c.symm_apply_apply _
    have hv : TopBetti.ingredients.compare m (c.symm (c f.toIntLinearMap)) = v :=
      (congrArg (TopBetti.ingredients.compare m) hf).trans (compare_apply m f)
    exact congrArg₂ (fun t (x : HQ ((F).univ m).X 1) ↦ sheafPullback t 1 x) ht hv
  exact congrArg (fun x ↦ abelianPeriodEquiv ((F).univ origin).X x (FixedMarkings origin l)) hp.symm

set_option maxHeartbeats 400000 in
/-- A locally constant comparison in a normalized transport induces the identity on marked degree one.
Source: G34 v1.5, §6 lem:locus l.354–360 (checked against source); `markedComparison_origin`. -/
theorem transportedMarking_eq_id_of_locallyConstant
    (β : ∀ m, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    (hβ : β origin = baseIso) (hφ : φ origin = Homeomorph.refl _)
    (h : IsLocallyConstant (G34PaperModuliA2W.markedComparison M relativeA q β φ)) (m : B) :
    transportedMarking M relativeA q baseIso φ m (β m) = LinearMap.id := by
  have := wtr_domain_connectedSpace 4
  apply LinearMap.ext
  intro v
  obtain ⟨f, rfl⟩ := (TopBetti.ingredients.compare origin).surjective v
  change (Λ →ₗ[ℤ] ℚ) at f
  apply (abelianPeriodEquiv ((F).univ origin).X).injective
  apply AddMonoidHom.ext
  intro l
  obtain ⟨k, rfl⟩ := (FixedMarkings origin).surjective l
  change abelianPeriodEquiv ((F).univ origin).X
    (transportedMarking M relativeA q baseIso φ m (β m)
      (TopBetti.ingredients.compare origin f.toAddMonoidHom.toIntLinearMap)) (FixedMarkings origin k) =
    abelianPeriodEquiv ((F).univ origin).X (TopBetti.ingredients.compare origin f) (FixedMarkings origin k)
  have hm := markedComparison_eq_transportedMarking M relativeA q baseIso φ β hβ m f.toAddMonoidHom k
  have hl := congrFun (congrFun (h.apply_eq_of_preconnectedSpace m origin) f.toAddMonoidHom) k
  have h₀ := G34PaperModuliA2W.markedComparison_origin M relativeA q β φ hφ f.toAddMonoidHom k
  exact hm.symm.trans (hl.trans (h₀.trans (TopBetti.ingredients_periods origin f k).symm))

private theorem cancel_marked_composition {U V W : Type} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] [Module ℚ U] [Module ℚ V] [Module ℚ W] (s : V ≃ₗ[ℚ] W) (t : W ≃ₗ[ℚ] U)
    (p q : U →ₗ[ℚ] V) (h : s.toLinearMap.comp (p.comp t.toLinearMap) =
      s.toLinearMap.comp (q.comp t.toLinearMap)) : p = q := by
  apply LinearMap.ext
  intro v
  obtain ⟨w, rfl⟩ := t.surjective v
  exact s.injective (LinearMap.congr_fun h w)

set_option maxHeartbeats 400000 in
private theorem pointedIso_eq_of_transportedMarking
    (m : B) (hP : IsProjective (b1_complexFiber relativeA (q m)).total.hom)
    (f g : (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    (hf : Point.map f.hom 1 = 1) (hg : Point.map g.hom 1 = 1)
    (hfg : transportedMarking M relativeA q baseIso φ m f =
      transportedMarking M relativeA q baseIso φ m g) : f = g := by
  let X := (b1_complexFiber relativeA (q m)).total
  let Y := ((F).univ m).X
  let : IsProjective X.hom := hP
  let : IsIntegral X.left := b1_baseChange_isIntegral_of_field relativeA (q m).left
  let e := (Point.isoMapHomeomorph baseIso).symm.trans (φ m)
  let s := pullbackHomeomorph e
  let t := (TopBetti.ingredients.compare origin).symm.trans (TopBetti.ingredients.compare m)
  have hmark (i : X ≅ Y) : transportedMarking M relativeA q baseIso φ m i =
      s.toLinearMap.comp ((homPullback i.hom 1).comp t.toLinearMap) := by
    change (pullbackHomeomorph (e.trans (Point.isoMapHomeomorph i))).toLinearMap.comp t.toLinearMap = _
    rw [pullbackHomeomorph_comp, pullbackHomeomorph_iso, LinearMap.comp_assoc]
  apply Iso.ext
  apply G34PaperModuliU4cPointed.pointed_hom_ext_of_homPullback f.hom g.hom hf hg
  exact cancel_marked_composition s t (homPullback f.hom 1) (homPullback g.hom 1)
    ((hmark f).symm.trans (hfg.trans (hmark g)))

section Origin

variable (X : B → Over (Spec (CommRingCat.of ℂ)))
  (α : ∀ m, (b1_complexFiber relativeA (q m)).total ≅ X m)
  (objIso0 : X origin ≅ ((F).univ origin).X)
  (hP : ∀ m : B, IsProjective (b1_complexFiber relativeA (q m)).total.hom)
  (hplane : ∀ m : B, fixedHodgePlane m =
    relativeHodgePlane M relativeA q (α origin ≪≫ objIso0) φ m (hP m))

include hplane in
private def identity_realized (m : B) :
    {f : (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X //
      Point.map f.hom 1 = 1 ∧
      transportedMarking M relativeA q (α origin ≪≫ objIso0) φ m f = LinearMap.id} := by
  apply G34PaperModuliU4cLocusRealization.pointedIso_of_transportedHodgePlane
    M relativeA q (α origin ≪≫ objIso0) φ m (hP m)
  exact ⟨Function.bijective_id, fun _ ↦ Iff.rfl, by
    simpa only [LinearMap.baseChange_id, Submodule.map_id] using hplane m⟩

/-- The canonical pointed re-marking at the prescribed origin isomorphism.
The pointwise witness is the GAGA algebraization of the complex-linear lift of the identity
in the transported and fixed lattice markings.
Source: G34 v1.5, §6 lem:locus l.354–360 (checked against source);
Serre, *Géométrie algébrique et géométrie analytique* (1956), Proposition 13. -/
@[no_expose] def reMarkingIso (m : B) : X m ≅ ((F).univ m).X :=
  (α m).symm ≪≫ (identity_realized M relativeA q φ X α objIso0 hP hplane m).val

private theorem reMarkingIso_pointwise (m : B) :
    Point.map (α m ≪≫ reMarkingIso M relativeA q φ X α objIso0 hP hplane m).hom 1 = 1 ∧
      transportedMarking M relativeA q (α origin ≪≫ objIso0) φ m
        (α m ≪≫ reMarkingIso M relativeA q φ X α objIso0 hP hplane m) = LinearMap.id := by
  have hc : α m ≪≫ reMarkingIso M relativeA q φ X α objIso0 hP hplane m =
      (identity_realized M relativeA q φ X α objIso0 hP hplane m).val :=
    Iso.self_symm_id_assoc _ _
  rw [hc]
  exact (identity_realized M relativeA q φ X α objIso0 hP hplane m).property

set_option maxHeartbeats 400000 in
/-- The algebraized re-marking has the prescribed origin value, preserves zero and has constant marked comparison.
Source: G34 v1.5, §6 lem:locus l.354–360 (checked against source); Serre, GAGA (1956), Proposition 13. -/
theorem reMarkingIso_spec
    (hφ : φ origin = Homeomorph.refl _) (h₀ : Point.map (α origin ≪≫ objIso0).hom 1 = 1) :
    reMarkingIso M relativeA q φ X α objIso0 hP hplane origin = objIso0 ∧
      (∀ m : B, Point.map (α m ≪≫ reMarkingIso M relativeA q φ X α objIso0 hP hplane m).hom 1 = 1) ∧
      IsLocallyConstant (G34PaperModuliA2W.markedComparison M relativeA q
        (fun m ↦ α m ≪≫ reMarkingIso M relativeA q φ X α objIso0 hP hplane m) φ) := by
  let β (m : B) := α m ≪≫ reMarkingIso M relativeA q φ X α objIso0 hP hplane m
  have hβ (m : B) := reMarkingIso_pointwise M relativeA q φ X α objIso0 hP hplane m
  have hbase : β origin = α origin ≪≫ objIso0 := by
    apply pointedIso_eq_of_transportedMarking M relativeA q (α origin ≪≫ objIso0) φ origin (hP origin)
      _ _ (hβ origin).1 h₀
    exact (hβ origin).2.trans
      (transportedMarking_origin_eq_id M relativeA q (α origin ≪≫ objIso0) φ hφ).symm
  refine ⟨?_, fun m ↦ (hβ m).1, ?_⟩
  · calc
      reMarkingIso M relativeA q φ X α objIso0 hP hplane origin = (α origin).symm ≪≫ β origin :=
        (Iso.symm_self_id_assoc (α origin) (reMarkingIso M relativeA q φ X α objIso0 hP hplane origin)).symm
      _ = (α origin).symm ≪≫ (α origin ≪≫ objIso0) := congrArg ((α origin).symm ≪≫ ·) hbase
      _ = objIso0 := Iso.symm_self_id_assoc (α origin) objIso0
  · exact markedComparison_of_constant_marking M relativeA q (α origin ≪≫ objIso0) φ β
      LinearMap.id (fun m ↦ (hβ m).2)

set_option maxHeartbeats 400000 in
/-- Any zero-preserving re-marking with the same origin isomorphism and locally constant comparison
is the algebraized re-marking.
Source: G34 v1.5, §6 lem:locus l.354–360 (checked against source);
Serre, GAGA (1956), Proposition 13; `CategoryTheory.Over.hom_ext_of_point_map`. -/
theorem reMarkingIso_unique (hφ : φ origin = Homeomorph.refl _)
    (objIso' : ∀ m, X m ≅ ((F).univ m).X) (h₀ : objIso' origin = objIso0)
    (hpoint : ∀ m, Point.map (α m ≪≫ objIso' m).hom 1 = 1)
    (hlc : IsLocallyConstant (G34PaperModuliA2W.markedComparison M relativeA q
      (fun m ↦ α m ≪≫ objIso' m) φ)) :
    objIso' = reMarkingIso M relativeA q φ X α objIso0 hP hplane := by
  let β (m : B) := α m ≪≫ objIso' m
  have hbase : β origin = α origin ≪≫ objIso0 := congrArg (α origin ≪≫ ·) h₀
  funext m
  have hβ := transportedMarking_eq_id_of_locallyConstant M relativeA q (α origin ≪≫ objIso0) φ
    β hbase hφ hlc m
  have hc := reMarkingIso_pointwise M relativeA q φ X α objIso0 hP hplane m
  have heq := pointedIso_eq_of_transportedMarking M relativeA q (α origin ≪≫ objIso0) φ m (hP m)
    (β m) _ (hpoint m) hc.1 (hβ.trans hc.2.symm)
  calc
    objIso' m = (α m).symm ≪≫ β m := (Iso.symm_self_id_assoc (α m) (objIso' m)).symm
    _ = (α m).symm ≪≫ (α m ≪≫ reMarkingIso M relativeA q φ X α objIso0 hP hplane m) :=
      congrArg ((α m).symm ≪≫ ·) heq
    _ = reMarkingIso M relativeA q φ X α objIso0 hP hplane m := Iso.symm_self_id_assoc (α m) _

end Origin

#print axioms markedComparison_of_constant_marking
#print axioms transportedMarking_eq_id_of_locallyConstant
#print axioms reMarkingIso
#print axioms reMarkingIso_spec
#print axioms reMarkingIso_unique

end G34PaperModuliU4cCanonical

end HodgeLean.Foundations.Program.G34Native
