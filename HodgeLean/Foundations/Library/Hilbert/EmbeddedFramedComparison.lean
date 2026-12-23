module

public import HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedComparisonProofs

/-! # The embedded framed classifying point at a coefficient evaluation

Implication from a framed family over the refined coefficient algebra and a
structured pullback at each retained evaluation to agreement of the FLT points
and identification of the embedded marked fibres.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus

/-- The FLT classifying point specializes at every retained coefficient
evaluation. The embedded point criterion gives an over-isomorphism commuting
with the embeddings and carrying zero and each level section.
Source: FLT, fermats-last-theorem (2026), at 6e837e75, Thm. `FramedPolarisedAbelianScheme.exists_isImmersion_proj_represents_embedded_of_isNoetherianRing` (checked against the port). -/
theorem embeddedFramed_compare_on_evaluations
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
              ∀ i, (Y'.P i).1 ≫ e.hom = ((Y w).P i).1) :=
  EmbeddedFramedComparisonProofs.embeddedFramed_compare_on_evaluations_aux hn a q q' hq F Y hY

#print axioms embeddedFramed_compare_on_evaluations

end HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
