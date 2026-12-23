module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningDefs
public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFibrePolynomial
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import HodgeLean.Foundations.Curves.Picard.Families.PullbackHelpers

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatPolynomialLocusProofs

/-- Every point of a scheme over `ℂ` is the image of the closed point of a geometric point: the
spectrum of an algebraic closure of its residue field. -/
theorem exists_geometricPoint_over (Y : Over (Spec ↧ℂ)) (y : Y.left) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ)
      (u : Over.mk s ⟶ Y), u.left (IsLocalRing.closedPoint K) = y := by
  let K := AlgebraicClosure (Y.left.residueField y)
  let g : Spec (CommRingCat.of K) ⟶ Y.left :=
    Spec.map (CommRingCat.ofHom (algebraMap (Y.left.residueField y) K)) ≫
      Y.left.fromSpecResidueField y
  refine ⟨K, inferInstance, inferInstance, g ≫ Y.hom, Over.homMk g rfl, ?_⟩
  show Y.left.fromSpecResidueField y
    ((Spec.map (CommRingCat.ofHom (algebraMap (Y.left.residueField y) K)))
      (IsLocalRing.closedPoint K)) = y
  exact Scheme.fromSpecResidueField_apply y _

#print axioms exists_geometricPoint_over

/-- The fibre test at a geometric point of a pulled-back family is the fibre test of the original
family at the composite point. -/
theorem fibreSectionsMatch_comap {n : ℕ} {P : Polynomial ℚ} {T T' : Over (Spec ↧ℂ)}
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData) (g : T' ⟶ T)
    (K : Type) [Field K] {s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ} (u : Over.mk s ⟶ T') :
    projectiveFibreSectionsMatch n (J.comap (productMap (degreeProjectiveSpace n) g)) K u P ↔
      projectiveFibreSectionsMatch n J K (u ≫ g) P := by
  dsimp only [projectiveFibreSectionsMatch]
  rw [HodgeLean.Foundations.Curves.Picard.Families.ideal_pullback_comp]

#print axioms fibreSectionsMatch_comap

theorem projectiveFlattening_flatPolynomialLocus_aux (n : ℕ) (P : Polynomial ℚ)
    (S : Over (Spec ↧ℂ)) [IsAffine S.left] [IsLocallyNoetherian S.left]
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (hflat : Flat (I.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom)) :
    ∃ U : S.left.Opens, IsAffine U.toScheme ∧ IsClosed (U : Set S.left) ∧
      ∀ (V : Over (Spec ↧ℂ)) (f : V ⟶ S),
        HasGeometricHilbertPolynomial (degreeProjectiveSpace n) V (projectiveDegreeTwist n) P
          (I.comap (productMap (degreeProjectiveSpace n) f)) ↔ Set.range f.left ⊆ (U : Set S.left) := by
  have hL := projectiveFibrePolynomial_isClopen n S I hflat P
  let U : S.left.Opens := ⟨residueFibrePolynomialLocus n I P, hL.isOpen⟩
  have : IsClosedImmersion U.ι := IsClosedImmersion.of_isPreimmersion U.ι (by
    rw [Scheme.Opens.range_ι]
    exact hL.isClosed)
  refine ⟨U, isAffine_of_isAffineHom U.ι, hL.isClosed, fun V f => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨K, _, _, s, u, hu⟩ := exists_geometricPoint_over V v
    have hmatch : projectiveFibreSectionsMatch n I K (u ≫ f) P :=
      (fibreSectionsMatch_comap I f K u).mp (h K s u)
    have hmem : f.left (u.left (IsLocalRing.closedPoint K)) ∈ residueFibrePolynomialLocus n I P :=
      (projectiveFibrePolynomial_mem_iff n S I P K (u ≫ f)).mpr hmatch
    rw [hu] at hmem
    exact hmem
  · intro K _ _ s u
    have hmem : (u ≫ f).left (IsLocalRing.closedPoint K) ∈ residueFibrePolynomialLocus n I P :=
      h ⟨u.left (IsLocalRing.closedPoint K), rfl⟩
    exact (fibreSectionsMatch_comap I f K u).mpr
      ((projectiveFibrePolynomial_mem_iff n S I P K (u ≫ f)).mp hmem)

#print axioms projectiveFlattening_flatPolynomialLocus_aux

end HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatPolynomialLocusProofs
