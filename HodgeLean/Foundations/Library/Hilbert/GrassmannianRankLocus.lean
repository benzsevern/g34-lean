module

public import HodgeLean.Foundations.Library.Hilbert.GrassmannianRankLocusProofs

@[expose] public section

/-! # The fixed-degree Grassmannian rank locus

Implication from the universal degree-D quotient and a rank bound to
determinantal equations and a complex-point criterion. The scope is
the multiplication locus for two consecutive degrees. Persistence and
recovery of saturated ideals belong to subsequent steps.
-/


open AlgebraicGeometry CategoryTheory MvPolynomial
open HodgeLean.Foundations.Algebraic
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

/-- The minors of the chart multiplication matrices define one ideal sheaf.
Source: Stacks Project, Tag 07Z6, Lemmas 15.8.1–2 and 15.8.4(3). -/
theorem exists_grassmannianRankIdeal (n D k N M s : ℕ)
    (e : homogeneousSubmodule (Fin (n + 1)) ℂ D ≃ₗ[ℂ] (Fin N → ℂ))
    (e' : homogeneousSubmodule (Fin (n + 1)) ℂ (D + 1) ≃ₗ[ℂ] (Fin M → ℂ)) :
    ∃ (hU : ∀ I : f5_PluckerIndex k N, IsAffineOpen (f5_complexChart k N I))
      (J : (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure).left.IdealSheafData), ∀ I : f5_PluckerIndex k N,
        J.ideal ⟨f5_complexChart k N I, hU I⟩ =
          grassmannianRankChartIdeal n D k N M (M - s) e e' I :=
  exists_grassmannianRankIdeal_aux n D k N M s e e'

example (n D k N M s : ℕ)
    (e : homogeneousSubmodule (Fin (n + 1)) ℂ D ≃ₗ[ℂ] (Fin N → ℂ))
    (e' : homogeneousSubmodule (Fin (n + 1)) ℂ (D + 1) ≃ₗ[ℂ] (Fin M → ℂ)) :
    ∃ (hU : ∀ I : f5_PluckerIndex k N, IsAffineOpen (f5_complexChart k N I))
      (J : (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure).left.IdealSheafData), ∀ I : f5_PluckerIndex k N,
        J.ideal ⟨f5_complexChart k N I, hU I⟩ =
          grassmannianRankChartIdeal n D k N M (M - s) e e' I :=
  exists_grassmannianRankIdeal n D k N M s e e'

/-- A complex point factors through the determinantal ideal exactly when the
next quotient has dimension at least the prescribed rank.
Source: Stacks Project, Tag 07Z6, Lemma 15.8.4(3), and Mathlib,
Submodule.finrank_quotient_add_finrank. -/
theorem grassmannianRankIdeal_le_pointKer_iff (n D k N M s : ℕ)
    (e : homogeneousSubmodule (Fin (n + 1)) ℂ D ≃ₗ[ℂ] (Fin N → ℂ))
    (e' : homogeneousSubmodule (Fin (n + 1)) ℂ (D + 1) ≃ₗ[ℂ] (Fin M → ℂ))
    (hs : s ≤ M)
    (hU : ∀ I : f5_PluckerIndex k N, IsAffineOpen (f5_complexChart k N I))
    (J : (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure).left.IdealSheafData)
    (hJ : ∀ I : f5_PluckerIndex k N,
        J.ideal ⟨f5_complexChart k N I, hU I⟩ =
          grassmannianRankChartIdeal n D k N M (M - s) e e' I)
    (g : ComplexPoint (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure)) :
    J ≤ g.left.ker ↔
      s ≤ Module.finrank ℂ
        (_ ⧸ nextDegreeProducts n D
          ((f5rep_complexEquiv g).toSubmodule.comap e.toLinearMap)) :=
  grassmannianRankIdeal_le_pointKer_iff_aux n D k N M s e e' hs hU J hJ g

example (n D k N M s : ℕ)
    (e : homogeneousSubmodule (Fin (n + 1)) ℂ D ≃ₗ[ℂ] (Fin N → ℂ))
    (e' : homogeneousSubmodule (Fin (n + 1)) ℂ (D + 1) ≃ₗ[ℂ] (Fin M → ℂ))
    (hs : s ≤ M)
    (hU : ∀ I : f5_PluckerIndex k N, IsAffineOpen (f5_complexChart k N I))
    (J : (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure).left.IdealSheafData)
    (hJ : ∀ I : f5_PluckerIndex k N,
        J.ideal ⟨f5_complexChart k N I, hU I⟩ =
          grassmannianRankChartIdeal n D k N M (M - s) e e' I)
    (g : ComplexPoint (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure)) :
    J ≤ g.left.ker ↔
      s ≤ Module.finrank ℂ
        (_ ⧸ nextDegreeProducts n D
          ((f5rep_complexEquiv g).toSubmodule.comap e.toLinearMap)) :=
  grassmannianRankIdeal_le_pointKer_iff n D k N M s e e' hs hU J hJ g

end HodgeLean.Foundations.Library.Hilbert
