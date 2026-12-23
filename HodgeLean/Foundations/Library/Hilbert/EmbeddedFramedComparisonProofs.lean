module

public import HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocusDefs
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.EmbeddedFramedComparisonProofs

/-- Proofs for the comparison on every retained evaluation. -/
theorem embeddedFramed_compare_on_evaluations_aux
    {R S W : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    [Algebra.FiniteType ℂ R] [Algebra.FiniteType ℂ S]
    {g N n : ℕ} (hn : IsUnit ((n : ℕ) : ℂ))
    (a : R →ₐ[ℂ] S) (q : W → R →ₐ[ℂ] ℂ) (q' : W → S →ₐ[ℂ] ℂ)
    (hq : EvaluationsOver a q q')
    (F : FramedPolarisedAbelianScheme g N n S)
    (Y : W → FramedPolarisedAbelianScheme g N n ℂ)
    (hY : ∀ w, FramedPolarisedAbelianScheme.IsPullback (q' w).toRingHom F (Y w)) :
    ∃ (H : Scheme) (M : ℕ)
      (j : H ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) ℂ))
      (_ : IsImmersion j)
      (pt : ∀ (T : Type) [CommRing T] [Algebra ℂ T],
        FramedPolarisedAbelianScheme g N n T →
          {h : (coefficientSpec T).left ⟶ H //
            h ≫ j ≫ ProjSpace.π ℂ M = (coefficientSpec T).hom}),
      ∀ w,
        (q' w).comp a = q w ∧
        (pt ℂ (Y w)).1 = (coefficientSpecMap (q' w)).left ≫ (pt S F).1 ∧
        ∀ Y' : FramedPolarisedAbelianScheme g N n ℂ,
          (FramedPolarisedAbelianScheme.IsPullback (q' w).toRingHom F Y' →
            (pt ℂ Y').1 = (coefficientSpecMap (q' w)).left ≫ (pt S F).1) ∧
          ((pt ℂ Y').1 = (coefficientSpecMap (q' w)).left ≫ (pt S F).1 ↔
            ∃ e : Y'.A ≅ (Y w).A,
              e.hom ≫ (Y w).f = Y'.f ∧
              e.hom ≫ (Y w).frame.toProj = Y'.frame.toProj ∧
              (Y'.L.one (𝟙 _)).1 ≫ e.hom = ((Y w).L.one (𝟙 _)).1 ∧
              ∀ i, (Y'.P i).1 ≫ e.hom = ((Y w).P i).1) := by
  obtain ⟨H, M, j, hj, _, _, pt, _, hcriterion, hnatural⟩ :=
    FramedPolarisedAbelianScheme.exists_isImmersion_proj_represents_embedded_of_isNoetherianRing
      g N n ℂ hn
  refine ⟨H, M, j, hj, pt, ?_⟩
  intro w
  have hpoint : (pt ℂ (Y w)).1 = (coefficientSpecMap (q' w)).left ≫ (pt S F).1 :=
    hnatural S ℂ (q' w) F (Y w) (hY w)
  refine ⟨hq w, hpoint, fun Y' ↦ ⟨hnatural S ℂ (q' w) F Y', ?_⟩⟩
  rw [← hpoint]
  constructor
  · intro heq
    obtain ⟨e, he, hframe, hzero, hlevel⟩ := (hcriterion ℂ Y' (Y w)).mp heq
    let : IsClosedImmersion (Y w).frame.toProj := (Y w).frame_isClosedImmersion
    refine ⟨e, he, hframe, ?_, fun i ↦ ?_⟩
    · rw [← cancel_mono (Y w).frame.toProj, Category.assoc, hframe]
      exact hzero
    · rw [← cancel_mono (Y w).frame.toProj, Category.assoc, hframe]
      exact hlevel i
  · rintro ⟨e, he, hframe, hzero, hlevel⟩
    refine (hcriterion ℂ Y' (Y w)).mpr ⟨e, he, hframe, ?_, fun i ↦ ?_⟩
    · rw [← hframe, ← Category.assoc, hzero]
    · rw [← hframe, ← Category.assoc, hlevel i]

#print axioms embeddedFramed_compare_on_evaluations_aux

end HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.EmbeddedFramedComparisonProofs
