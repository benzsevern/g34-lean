module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningDefs
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningFollowups
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatPolynomialLocusProofs
import HodgeLean.Foundations.Library.BaseChange.ImmersionResidueLift
import HodgeLean.Foundations.Library.BaseChange.ProjectivePullbackSnd
import HodgeLean.Foundations.Program.G32Native.PolynomialProjProjective

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap ideal_pullback_comp)
open HodgeLean.Foundations.Curves.Picard.LineBundles (ideal_parameter_square)

namespace HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningFibrePolynomialsProofs

private theorem lift_geometricPoint {K : Type} [Field K] {S T : Over (Spec ↧ℂ)}
    {s : Spec (.of K) ⟶ Spec ↧ℂ} (t : Over.mk s ⟶ S) (g : T ⟶ S)
    [IsImmersion g.left] (y : T.left)
    (hy : g.left y = t.left (IsLocalRing.closedPoint K)) :
    ∃ u : Over.mk s ⟶ T, u ≫ g = t ∧ u.left (IsLocalRing.closedPoint K) = y := by
  let c := IsLocalRing.closedPoint K
  obtain ⟨j, hj⟩ : ∃ j : Spec (S.left.residueField (t.left c)) ⟶ T.left,
      j ≫ g.left = S.left.fromSpecResidueField (t.left c) := by
    rw [← hy]
    exact BaseChange.ImmersionResidueLift.fromSpecResidueField_lift_of_surjectiveOnStalks g.left y
  let f := Spec.map (S.left.descResidueField (Scheme.stalkClosedPointTo t.left)) ≫ j
  have hf : f ≫ g.left = t.left := by
    dsimp only [f]
    rw [Category.assoc, hj]
    exact Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K _ t.left
  let u : Over.mk s ⟶ T := Over.homMk f (by
    change f ≫ T.hom = s
    rw [← Over.w g, ← Category.assoc, hf, Over.w t]
    rfl)
  refine ⟨u, Over.OverMorphism.ext hf, ?_⟩
  apply g.left.isEmbedding.injective
  exact ((Scheme.Hom.comp_apply f g.left c).symm.trans (congrArg (fun k : Spec (.of K) ⟶ S.left => k c) hf)).trans hy.symm

private theorem affine_finite_fibrePolynomials (n : ℕ) {S : Over (Spec ↧ℂ)}
    [IsAffine S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) :
    ∃ Qs : Finset (Polynomial ℚ), ∀ (K : Type) [Field K] [IsAlgClosed K]
      (s : Spec (.of K) ⟶ Spec ↧ℂ) (t : Over.mk s ⟶ S),
      ∃ Q ∈ Qs, IsFixedHilbertFamily (degreeProjectiveSpace n) (Over.mk s)
        (projectiveDegreeTwist n) Q (J.comap (productMap (degreeProjectiveSpace n) t)) := by
  classical
  let X := degreeProjectiveSpace n
  obtain ⟨m, T, g, hg, hcover⟩ := projectiveFlattening_exists_finite_reduced_affine_flat_strata n J
  let I (i : Fin m) := J.comap (productMap X (g i))
  have hpoly (i : Fin m) :
      ∃ Q : (T i).left → Polynomial ℚ, IsLocallyConstant Q ∧
        ∀ y, y ∈ residueFibrePolynomialLocus n (I i) (Q y) := by
    letI : IsLocallyNoetherian (T i).left := (hg i).2.1
    exact projectiveFibrePolynomial_locallyConstant n (T i) (I i) (hg i).2.2.2.2
  choose Q hQ hres using hpoly
  let F (i : Fin m) : Finset (Polynomial ℚ) := by
    letI : IsAffine (T i).left := (hg i).1
    exact (hQ i).range_finite.toFinset
  refine ⟨Finset.univ.biUnion F, fun K _ _ s t => ?_⟩
  let c := IsLocalRing.closedPoint K
  obtain ⟨i, y, hy⟩ := hcover (t.left c)
  have hmem : Q i y ∈ F i := by
    letI : IsAffine (T i).left := (hg i).1
    show Q i y ∈ (hQ i).range_finite.toFinset
    rw [Set.Finite.mem_toFinset]
    exact ⟨y, rfl⟩
  refine ⟨Q i y, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩, ?_⟩
  letI : IsImmersion (g i).left := (hg i).2.2.2.1
  letI : IsLocallyNoetherian (T i).left := (hg i).2.1
  obtain ⟨u, hcomp, hu⟩ := lift_geometricPoint t (g i) y hy
  have hJ : (I i).comap (productMap X u) = J.comap (productMap X t) := by
    change (J.comap (productMap X (g i))).comap (productMap X u) = _
    rw [← ideal_pullback_comp, hcomp]
  change IsFixedHilbertFamily X _ _ _ (J.comap (productMap X t))
  rw [← hJ]
  let q := pullback.snd X.hom (T i).hom
  let p := (I i).subschemeι ≫ q
  letI : IsProjective X.hom := HodgeLean.Foundations.Program.g32l4_polynomialProj_isProjective ℂ n
  letI : IsProjective q := BaseChange.projective_pullback_snd _ _
  letI : IsProper q := IsProjective.isProper
  have hfp : LocallyOfFinitePresentation p :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hsq := ideal_parameter_square X u (I i)
  refine ⟨MorphismProperty.of_isPullback (P := @Flat) hsq (hg i).2.2.2.2,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hsq hfp,
    MorphismProperty.of_isPullback (P := @QuasiCompact) hsq (inferInstanceAs (QuasiCompact p)),
    MorphismProperty.of_isPullback (P := @QuasiSeparated) hsq (inferInstanceAs (QuasiSeparated p)), ?_⟩
  intro L _ _ s' v
  apply (ProjectiveFlatPolynomialLocusProofs.fibreSectionsMatch_comap (I i) u L v).2
  apply (projectiveFibrePolynomial_mem_iff n (T i) (I i) (Q i y) L (v ≫ u)).1
  change u.left (v.left (IsLocalRing.closedPoint L)) ∈ residueFibrePolynomialLocus n (I i) (Q i y)
  have hv : v.left (IsLocalRing.closedPoint L) = c :=
    Subsingleton.elim (α := PrimeSpectrum K) _ _
  rw [hv, hu]
  exact hres i y

/-- Finitely many polynomials account for the closed family on every geometric point of a compact
locally Noetherian base. Affine charts use a finite stratification by reduced flat families. -/
theorem finite_fibrePolynomials (n : ℕ) {S : Over (Spec ↧ℂ)}
    [CompactSpace S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) :
    ∃ Qs : Finset (Polynomial ℚ), ∀ (K : Type) [Field K] [IsAlgClosed K]
      (s : Spec (.of K) ⟶ Spec ↧ℂ) (t : Over.mk s ⟶ S),
      ∃ Q ∈ Qs, IsFixedHilbertFamily (degreeProjectiveSpace n) (Over.mk s)
        (projectiveDegreeTwist n) Q (J.comap (productMap (degreeProjectiveSpace n) t)) := by
  classical
  let X := degreeProjectiveSpace n
  have hnbhd (x : S.left) : ∃ U : S.left.Opens, IsAffineOpen U ∧ x ∈ U := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      S.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨U, hU, hxU⟩
  choose U ha hx using hnbhd
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x => ((U x : S.left.Opens) : Set S.left))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let S' (x : S.left) := Over.mk ((U x).ι ≫ S.hom)
  let j (x : S.left) : S' x ⟶ S := Over.homMk (U x).ι rfl
  choose Q hQ using fun x => @affine_finite_fibrePolynomials n (S' x)
    (ha x) (isLocallyNoetherian_of_isOpenImmersion (U x).ι) (J.comap (productMap X (j x)))
  refine ⟨F.biUnion Q, fun K _ _ s t => ?_⟩
  let c := IsLocalRing.closedPoint K
  have ht := hF (Set.mem_univ (t.left c))
  simp only [Set.mem_iUnion] at ht
  obtain ⟨x, hxF, htx⟩ := ht
  letI : IsImmersion (j x).left := inferInstanceAs (IsImmersion (U x).ι)
  obtain ⟨u, hu, -⟩ := lift_geometricPoint t (j x) ⟨t.left c, htx⟩ rfl
  obtain ⟨P, hP, h⟩ := hQ x K s u
  have he : (J.comap (productMap X (j x))).comap (productMap X u) =
      J.comap (productMap X t) := by rw [← ideal_pullback_comp, hu]
  rw [he] at h
  exact ⟨P, Finset.mem_biUnion.mpr ⟨x, hxF, hP⟩, h⟩

#print axioms finite_fibrePolynomials

end HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningFibrePolynomialsProofs
