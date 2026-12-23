module

public import HodgeLean.Foundations.Library.Hilbert.FixedHilbertRepresentationDefs
public import HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotientDefs

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeLean.Foundations.Library.Hilbert.ProductHilbertPullback

/-- The projection of a product with complex projective space onto the base.
Source: Mathlib, `CategoryTheory.Limits.pullback.fst`. -/
abbrev projection (S : Over (Spec ↧ℂ)) (N : ℕ) :=
  pullback.fst S.hom (degreeProjectiveSpace N).hom

/-- Identify the relative product over a test scheme with its absolute product.
Source: Mathlib, `CategoryTheory.Limits.pullbackRightPullbackFstIso`. -/
def comparison (S : Over (Spec ↧ℂ)) (N : ℕ) {T : Scheme.{0}} (t : T ⟶ S.left) :
    pullback (projection S N) t ≅ pullback (degreeProjectiveSpace N).hom (t ≫ S.hom) :=
  pullbackSymmetry _ _ ≪≫ pullbackRightPullbackFstIso S.hom (degreeProjectiveSpace N).hom t ≪≫
    pullbackSymmetry _ _

/-- The comparison preserves the map to the test scheme.
Source: Mathlib, `CategoryTheory.Limits.pullbackRightPullbackFstIso_hom_fst`. -/
@[reassoc]
theorem comparison_snd (S : Over (Spec ↧ℂ)) (N : ℕ) {T : Scheme.{0}} (t : T ⟶ S.left) :
    (comparison S N t).hom ≫ pullback.snd (degreeProjectiveSpace N).hom (t ≫ S.hom) =
      pullback.snd (projection S N) t := by
  simp [comparison, projection]

/-- The comparison preserves the map to projective space.
Source: Mathlib, `CategoryTheory.Limits.pullbackRightPullbackFstIso_hom_snd`. -/
@[reassoc]
theorem comparison_fst (S : Over (Spec ↧ℂ)) (N : ℕ) {T : Scheme.{0}} (t : T ⟶ S.left) :
    (comparison S N t).hom ≫ pullback.fst (degreeProjectiveSpace N).hom (t ≫ S.hom) =
      pullback.fst (projection S N) t ≫ pullback.snd S.hom (degreeProjectiveSpace N).hom := by
  simp [comparison, projection]

/-- A test scheme over the base, viewed over the ground scheme.
Source: Mathlib, `CategoryTheory.Over.mk` and composition. -/
abbrev overGround (S : Over (Spec ↧ℂ)) (T : Over S.left) : Over (Spec ↧ℂ) :=
  Over.mk (T.hom ≫ S.hom)

/-- View a map over the base as a map over the ground scheme.
Source: Mathlib, `CategoryTheory.Over.homMk` and `CategoryTheory.Over.w`. -/
def overGroundMap {S : Over (Spec ↧ℂ)} {T U : Over S.left} (g : T ⟶ U) :
    overGround S T ⟶ overGround S U :=
  Over.homMk g.left (by simp [overGround, ← Category.assoc])

#print axioms comparison_snd
#print axioms comparison_fst

end HodgeLean.Foundations.Library.Hilbert.ProductHilbertPullback
