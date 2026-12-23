module

public import HodgeLean.Foundations.Library.Hilbert.RelativeHilbertPresentationInputs
import HodgeLean.Foundations.Algebraic.GrassmannianProjProofs
import HodgeLean.Foundations.Library.Hilbert.AbsoluteProjectiveHilbert
import HodgeLean.Foundations.Library.Hilbert.ProductHilbertRepresentative
import HodgeLean.Foundations.Library.Hilbert.RelativeHilbertClosedEmbedding
import HodgeLean.Foundations.Program.G32Native.PolynomialProjProjective

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (productMap)
open HodgeLean.Foundations.Program.G34Native (RelativeHilbertRepresentative)

namespace HodgeLean.Foundations.Library.Hilbert

open RelativeHilbertPresentationInputs

namespace RelativeHilbertPresentationProofs

/-- The named absolute Hilbert input, with the branch statement. -/
theorem absoluteProjectiveHilbert_input_aux (N : ℕ) (P : Polynomial ℚ) :
    ∃ (H : Over (Spec ↧ℂ)) (_ : IsProjective H.hom)
      (Z : (fixedHilbertPresheaf (degreeProjectiveSpace N) (projectiveDegreeTwist N) P).obj
        (Opposite.op H)),
      ∀ (T : Over (Spec ↧ℂ))
        (D : (fixedHilbertPresheaf (degreeProjectiveSpace N) (projectiveDegreeTwist N) P).obj
          (Opposite.op T)),
        ∃! g : T ⟶ H, Z.val.comap (productMap (degreeProjectiveSpace N) g) = D.val := by
  exact absoluteProjectiveHilbert N P

/-- The U11 existence input, using the supplied U7 absolute representative. -/
theorem exists_relativeHilbertRepresentative_of_closedEmbedding_aux
    (absolute : AbsoluteProjectiveHilbert)
    (S : Over (Spec ↧ℂ)) [IsLocallyNoetherian S.left] {X : Scheme.{0}} (f : X ⟶ S.left)
    (N : ℕ) (pol : X ⟶ (degreeProjectiveSpace N).left)
    (hover : f ≫ S.hom = pol ≫ (degreeProjectiveSpace N).hom)
    (hemb : IsClosedImmersion (pullback.lift f pol hover)) (P : Polynomial ℚ) :
    Nonempty (RelativeHilbertRepresentative f
      (fun d ↦ (Scheme.Modules.pullback pol).obj (projectiveDegreeTwist N d)) P) := by
  obtain ⟨R⟩ := productHilbertRepresentative absolute S N P
  let p := pullback.fst S.hom (degreeProjectiveSpace N).hom
  let e := pullback.lift f pol hover
  haveI : IsProjective p :=
    HodgeLean.Foundations.Algebraic.GrassmannianProj_isProjective_pullback_fst _ _
      (HodgeLean.Foundations.Program.g32l4_polynomialProj_isProjective ℂ N)
  letI : IsClosedImmersion e := hemb
  refine RelativeHilbertClosedEmbedding.restrict_to_closedEmbedding p f e (by simp [p, e]) _ _ (fun d ↦ ⟨?_⟩) P R
  exact (Scheme.Modules.pullbackCongr
    (show pol = e ≫ pullback.snd S.hom (degreeProjectiveSpace N).hom by simp [e])).app _ ≪≫
    ((Scheme.Modules.pullbackComp e (pullback.snd S.hom (degreeProjectiveSpace N).hom)).app _).symm

#print axioms absoluteProjectiveHilbert_input_aux
#print axioms exists_relativeHilbertRepresentative_of_closedEmbedding_aux

/-- Existence of the U11 representative with the twists pulled back along the embedding. -/
theorem exists_relativeHilbertRepresentative_of_absolute_aux (absolute : AbsoluteProjectiveHilbert)
    (S : Over (Spec ↧ℂ)) [IsLocallyNoetherian S.left] {X : Scheme.{0}} (f : X ⟶ S.left)
    (N : ℕ) (pol : X ⟶ (degreeProjectiveSpace N).left)
    (hover : f ≫ S.hom = pol ≫ (degreeProjectiveSpace N).hom)
    (hemb : IsClosedImmersion (pullback.lift f pol hover)) (P : Polynomial ℚ) :
    Nonempty (RelativeHilbertRepresentative f
      (fun d ↦ (Scheme.Modules.pullback pol).obj (projectiveDegreeTwist N d)) P) := by
  obtain ⟨R⟩ := productHilbertRepresentative absolute S N P
  let p := pullback.fst S.hom (degreeProjectiveSpace N).hom
  let e := pullback.lift f pol hover
  haveI : IsProjective p :=
    HodgeLean.Foundations.Algebraic.GrassmannianProj_isProjective_pullback_fst _ _
      (HodgeLean.Foundations.Program.g32l4_polynomialProj_isProjective ℂ N)
  letI : IsClosedImmersion e := hemb
  refine RelativeHilbertClosedEmbedding.restrict_to_closedEmbedding p f e (by simp [p, e])
    _ _ (fun d ↦ ⟨?_⟩) P R
  exact (Scheme.Modules.pullbackCongr
    (show pol = e ≫ pullback.snd S.hom (degreeProjectiveSpace N).hom by simp [e])).app _ ≪≫
    ((Scheme.Modules.pullbackComp e (pullback.snd S.hom (degreeProjectiveSpace N).hom)).app _).symm

#print axioms exists_relativeHilbertRepresentative_of_absolute_aux

end RelativeHilbertPresentationProofs

end HodgeLean.Foundations.Library.Hilbert
