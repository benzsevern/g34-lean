module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.GrassmannianHilbertLocusDefs
public import HodgeLean.Foundations.Library.Hilbert.ValuativeClosedImmersion

/-! # Closedness of a Hilbert stratum from valuative extension (H-hilb unit U5, assembly step)

PAPER: weil-qsqrt3-v1.5.tex l.357 ("the standard argument with relative Hilbert schemes", citing
Voisin II §3.3.2 pp.90-94 and the proofs of Thms 7.19 and 8.26). Paper silent; standard source
Nitsure, FGA Explained ch.5 §5.6 (closedness via the valuative criterion: flat limits over a DVR),
and Hartshorne III Prop. 9.8 (flat limit of a family over a DVR), neither citation checked against
the text.

For a stratum `L : GrassmannianHilbertStratum n d k P`, the valuative extension property says: for
every valuation ring `R` over `ℂ` with fraction field `K` and every `g : Spec R ⟶ Gr` over `ℂ`, if
the evaluated kernel family pulled back along `Spec K ⟶ Spec R ⟶ Gr` is a flat family with Hilbert
polynomial `P`, then so is the family pulled back along `g`. Through `factor_iff` this is the
existence half of the valuative criterion for `L.immersion`; the immersion is quasi-compact since
`Gr` is locally Noetherian, so `isClosedImmersion_of_valuativeExistence` makes it a closed
immersion.

Implication from the valuative extension property; the property itself is
`grassmannianHilbertLocus_valuativeExtension` (`GrassmannianHilbertClosed`).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

namespace GrassmannianHilbertStratum

/-- The immersion of a stratum is an immersion: a closed immersion into an open followed by the
open immersion.
Source: Stacks Project (2026 online version), Tag 01QN (immersions; a closed immersion followed
by an open immersion is an immersion), citation not checked against the text. -/
theorem isImmersion_immersion {n d k : ℕ} {P : Polynomial ℚ}
    (L : GrassmannianHilbertStratum n d k P) : IsImmersion L.immersion := by
  unfold GrassmannianHilbertStratum.immersion
  infer_instance

/-- The immersion of a stratum is quasi-compact: the open immersion into the locally Noetherian
Grassmannian is quasi-compact, and so is the closed immersion.
Source: Stacks Project (2026 online version), Tag 01OX (open immersions into a locally Noetherian
scheme are quasi-compact), through Mathlib's instance of that tag. -/
theorem quasiCompact_immersion {n d k : ℕ} {P : Polynomial ℚ}
    (L : GrassmannianHilbertStratum n d k P) : QuasiCompact L.immersion := by
  unfold GrassmannianHilbertStratum.immersion
  infer_instance

/-- The valuative extension property of a stratum gives the existence half of the valuative
criterion for its immersion: the lift of a valuative square is the factorization through the stratum
that `factor_iff` provides. Source: Nitsure, Construction of Hilbert and Quot Schemes,
arXiv:math/0504590v1 (2005), §5 (the Hilbert scheme is closed in the Grassmannian, by the valuative
criterion), citation not checked against the text; Stacks Project (2026 online version), Tag 01KF.
-/
theorem valuativeExistence_of_extension {n d k : ℕ} {P : Polynomial ℚ}
    (L : GrassmannianHilbertStratum n d k P)
    (hext : ∀ (R : Type) [CommRing R] [IsDomain R] [ValuationRing R] (K : Type) [Field K]
      [Algebra R K] [IsFractionRing R K] (s : Spec ↧R ⟶ Spec ↧ℂ)
      (g : Over.mk s ⟶ projectiveDegreeGrassmannian n d k),
      IsFixedHilbertFamily (degreeProjectiveSpace n)
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s)) (projectiveDegreeTwist n) P
        ((grassmannianUniversalDegreeIdeal n d k).comap (productMap (degreeProjectiveSpace n)
          ((Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) :
            Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s) ⟶ Over.mk s) ≫ g))) →
      IsFixedHilbertFamily (degreeProjectiveSpace n) (Over.mk s) (projectiveDegreeTwist n) P
        ((grassmannianUniversalDegreeIdeal n d k).comap (productMap (degreeProjectiveSpace n) g))) :
    ValuativeCriterion.Existence L.immersion := by
  intro S
  haveI : Mono L.immersion := by
    unfold GrassmannianHilbertStratum.immersion
    infer_instance
  have hw : S.i₁ ≫ L.immersion =
      Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ S.i₂ := S.commSq.w
  have hK := (L.factor_iff
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫
      (S.i₂ ≫ (projectiveDegreeGrassmannian n d k).hom)))
    ((Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K))) :
        Over.mk (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫
          (S.i₂ ≫ (projectiveDegreeGrassmannian n d k).hom)) ⟶
        Over.mk (S.i₂ ≫ (projectiveDegreeGrassmannian n d k).hom)) ≫
      (Over.homMk S.i₂ rfl :
        Over.mk (S.i₂ ≫ (projectiveDegreeGrassmannian n d k).hom) ⟶
          projectiveDegreeGrassmannian n d k))).1
    ⟨S.i₁, hw, fun h hh => (cancel_mono L.immersion).1 (hh.trans hw.symm)⟩
  have hR := hext S.R S.K (S.i₂ ≫ (projectiveDegreeGrassmannian n d k).hom)
    (Over.homMk S.i₂ rfl) hK
  obtain ⟨h, hh, -⟩ := (L.factor_iff _ _).2 hR
  have hh' : h ≫ L.immersion = S.i₂ := hh
  exact ⟨⟨{ l := h
            fac_left := (cancel_mono L.immersion).1 (by rw [Category.assoc, hh', hw])
            fac_right := hh' }⟩⟩

/-- A stratum with the valuative extension property is a closed subscheme of the Grassmannian.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005), §5
(closedness of the Hilbert scheme in the Grassmannian), citation not checked against the text;
Stacks Project (2026 online version), Tag 01KF. -/
theorem isClosedImmersion_of_extension {n d k : ℕ} {P : Polynomial ℚ}
    (L : GrassmannianHilbertStratum n d k P)
    (hext : ∀ (R : Type) [CommRing R] [IsDomain R] [ValuationRing R] (K : Type) [Field K]
      [Algebra R K] [IsFractionRing R K] (s : Spec ↧R ⟶ Spec ↧ℂ)
      (g : Over.mk s ⟶ projectiveDegreeGrassmannian n d k),
      IsFixedHilbertFamily (degreeProjectiveSpace n)
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s)) (projectiveDegreeTwist n) P
        ((grassmannianUniversalDegreeIdeal n d k).comap (productMap (degreeProjectiveSpace n)
          ((Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) :
            Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s) ⟶ Over.mk s) ≫ g))) →
      IsFixedHilbertFamily (degreeProjectiveSpace n) (Over.mk s) (projectiveDegreeTwist n) P
        ((grassmannianUniversalDegreeIdeal n d k).comap (productMap (degreeProjectiveSpace n) g))) :
    IsClosedImmersion L.immersion := by
  haveI := L.isImmersion_immersion
  haveI := L.quasiCompact_immersion
  exact isClosedImmersion_of_valuativeExistence L.immersion (L.valuativeExistence_of_extension hext)

end GrassmannianHilbertStratum

example {n d k : ℕ} {P : Polynomial ℚ} (L : GrassmannianHilbertStratum n d k P) :
    QuasiCompact L.immersion :=
  L.quasiCompact_immersion

#print axioms GrassmannianHilbertStratum.isImmersion_immersion
#print axioms GrassmannianHilbertStratum.quasiCompact_immersion
#print axioms GrassmannianHilbertStratum.valuativeExistence_of_extension
#print axioms GrassmannianHilbertStratum.isClosedImmersion_of_extension

end HodgeLean.Foundations.Library.Hilbert
