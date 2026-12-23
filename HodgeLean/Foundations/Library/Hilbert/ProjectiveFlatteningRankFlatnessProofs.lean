module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningGradedDefs
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningGradedSteps
import HodgeLean.Foundations.Library.Hilbert.ProjectiveCoordinateIdeal
import HodgeLean.Foundations.Library.Hilbert.ProjectivePresentsBaseChange
import HodgeLean.Foundations.Library.Hilbert.FittingRankWindowProofs
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningCoherence
import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.DivisorPullbackSquares
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import HodgeLean.Ported.Hironaka.Algebra.Proj.BaseChange
import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.ModulePresheafCechFiniteUnitClosedImmersionProj
import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafLocalization

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

namespace ProjectiveFlatteningRankFlatnessProofs

attribute [local instance] MvPolynomial.gradedAlgebra

open MvPolynomial TopologicalSpace HomogeneousLocalization
open Scheme.Modules.GlueOfCocycle

private theorem gradedSectionsComparison (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (I : Ideal (MvPolynomial (Fin (n + 1)) Γ(S.left, ⊤)))
    (hIJ : ProjectiveGradedPresents n I J) :
    ∃ D : ℕ, ∀ d ≥ D,
      Nonempty (projectiveGradedQuotient n I d ≃ₗ[Γ(S.left, ⊤)]
        Γ(projectiveFlatteningSections n J d, ⊤)) := by
  letI : IsNoetherianRing Γ(S.left, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  obtain ⟨D₁, h₁⟩ := ProjectiveFlatteningGradedSteps.gradedSaturationEventually n I hIJ.1
  obtain ⟨D₂, h₂⟩ := ProjectiveFlatteningGradedSteps.gradedSectionsSurjective n J I hIJ
  refine ⟨max D₁ D₂, fun d hd => ?_⟩
  obtain ⟨u, hu, hker⟩ := h₂ d ((le_max_right D₁ D₂).trans hd)
  let H := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤) d
  let W := (I.restrictScalars Γ(S.left, ⊤)).comap H.subtype
  have he : W = LinearMap.ker u := by
    ext p
    change p.val ∈ I ↔ u p = 0
    exact ((h₁ d ((le_max_left D₁ D₂).trans hd) p).symm).trans (hker p).symm
  exact ⟨(Submodule.quotEquivOfEq _ _ he).trans (u.quotKerEquivOfSurjective hu)⟩


private theorem flatOfGradedTail (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (I : Ideal (MvPolynomial (Fin (n + 1)) Γ(S.left, ⊤)))
    (hIJ : ProjectiveGradedPresents n I J)
    (A : Type) [CommRing A] [Algebra Γ(S.left, ⊤) A] (D : ℕ) :
    let X := degreeProjectiveSpace n
    let f := Spec.map (CommRingCat.ofHom (algebraMap Γ(S.left, ⊤) A)) ≫ S.left.isoSpec.inv
    let T := Over.mk (f ≫ S.hom)
    let g : T ⟶ S := Over.homMk f rfl
    let IA := Ideal.map (MvPolynomial.map (algebraMap Γ(S.left, ⊤) A)) I
    (∀ d ≥ D, Module.Flat A (projectiveGradedQuotient n IA d)) →
      Flat ((J.comap (productMap X g)).subschemeι ≫ pullback.snd X.hom T.hom) := by
  intro X f T g IA h
  obtain ⟨hcover, hchart⟩ := ProjectiveFlatteningGradedSteps.gradedChartCover n J I hIJ A
  let K := J.comap (productMap X g)
  let π := K.subschemeι ≫ pullback.snd X.hom T.hom
  let U := fun i : Fin (n + 1) =>
    (K.subschemeι ≫ pullback.fst X.hom T.hom) ⁻¹ᵁ ProjSpace.standardOpen ℂ n i
  refine Flat.of_stalkMap π fun x => ?_
  obtain ⟨i, hi⟩ := hcover.exists_mem x
  obtain ⟨e, he⟩ := hchart i
  have hflat : Flat (Spec.map (CommRingCat.ofHom
      (ProjectiveFlatteningGradedSteps.gradedChartMap n IA i))) :=
    Flat.SpecMap_iff.mpr (ProjectiveFlatteningGradedSteps.gradedChartRingFlat n IA D h i)
  letI := hflat
  have hcomp : Flat (e.hom ≫ Spec.map (CommRingCat.ofHom
      (ProjectiveFlatteningGradedSteps.gradedChartMap n IA i))) := inferInstance
  have hchartFlat : Flat ((U i).ι ≫ π) := he ▸ hcomp
  letI := hchartFlat
  let y : (U i).toScheme := ⟨x, hi⟩
  change (π.stalkMap ((U i).ι y)).hom.Flat
  apply (RingHom.Flat.respectsIso.cancel_right_isIso
    (π.stalkMap ((U i).ι y)) ((U i).ι.stalkMap y)).mp
  rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp]
  exact Flat.stalkMap ((U i).ι ≫ π) y


open HodgeLean.Foundations.Curves.Picard.LineBundles (ideal_parameter_square)

/-- If the intrinsic high twists of a projective closed family over an affine Noetherian
scheme are locally free of fixed rank in each degree, then the projection is flat. -/
theorem affine_flat_of_locallyFreeTail (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (D : ℕ) (h : ∀ d ≥ D, ∃ r : ℕ, f5_IsLocallyFreeOfRank r (projectiveFlatteningSections n J d)) :
    Flat (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom) := by
  let R := Γ(S.left, ⊤)
  obtain ⟨e, hf, hs⟩ := ProjectivePresentsBaseChange.exists_presentingIso n (S := S)
  let K := J.comap e.hom
  let I := ProjectiveCoordinateIdeal.presentationIdeal K.subschemeι
  have hI : ProjectiveGradedPresents n I J := by
    refine ⟨ProjectiveCoordinateIdeal.presentationIdeal_homogeneous K.subschemeι, e, hf, hs,
      fun i d f ↦ ?_⟩
    simpa only [K.ker_subschemeι] using
      (ProjectiveCoordinateIdeal.presentationIdeal_localizes K.subschemeι i f)
  obtain ⟨E, hE⟩ := gradedSectionsComparison n J I hI
  letI : Algebra R R := Algebra.id R
  let X := degreeProjectiveSpace n
  let f := Spec.map (CommRingCat.ofHom (algebraMap R R)) ≫ S.left.isoSpec.inv
  let T := Over.mk (f ≫ S.hom)
  let g : T ⟶ S := Over.homMk f rfl
  have htail : ∀ d ≥ max D E, Module.Flat R (projectiveGradedQuotient n
      (Ideal.map (MvPolynomial.map (algebraMap R R)) I) d) := by
    intro d hd
    obtain ⟨e⟩ := hE d ((le_max_right D E).trans hd)
    obtain ⟨r, hr⟩ := h d ((le_max_left D E).trans hd)
    obtain ⟨hqc, hft⟩ := projectiveFlatteningSections_coherent n J d
    letI := hqc
    letI := hft
    letI := FittingRankWindowProofs.flat_sections_of_locallyFree
      (projectiveFlatteningSections n J d) hr ⟨⊤, isAffineOpen_top S.left⟩
    have he : Ideal.map (MvPolynomial.map (algebraMap R R)) I = I := by
      rw [Algebra.algebraMap_self]
      have hm : MvPolynomial.map (RingHom.id R) =
          RingHom.id (MvPolynomial (Fin (n + 1)) R) :=
        RingHom.ext MvPolynomial.map_id
      rw [hm, Ideal.map_id]
    rw [he]
    exact Module.Flat.of_linearEquiv e
  have hq := flatOfGradedTail n J I hI R (max D E) htail
  change Flat ((J.comap (productMap X g)).subschemeι ≫ pullback.snd X.hom T.hom) at hq
  have hf : f = S.left.isoSpec.inv := by
    dsimp only [f]
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  letI : IsIso g.left := by
    change IsIso f
    rw [hf]
    infer_instance
  let a := (J.comapIso (productMap X g)).hom ≫ pullback.snd _ _
  let p := J.subschemeι ≫ pullback.snd X.hom S.hom
  have hsq := ideal_parameter_square X g J
  letI : IsIso a := hsq.isIso_fst_of_isIso
  have hcomp : Flat (a ≫ p) := by
    rw [hsq.w]
    letI := hq
    infer_instance
  change Flat p
  rw [← IsIso.inv_hom_id_assoc a p]
  letI := hcomp
  infer_instance

#print axioms affine_flat_of_locallyFreeTail

end ProjectiveFlatteningRankFlatnessProofs

end HodgeLean.Foundations.Library.Hilbert
