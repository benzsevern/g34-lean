module

public import HodgeLean.Foundations.Library.Hilbert.FixedPolynomialEquationIdealProofs
import HodgeLean.Foundations.Library.Hilbert.EquationPoints

/-! # Absolute fixed-polynomial equation ideals

Implication from the supplied growth and persistence criterion for saturated
ideals in projective space. Relative fibre incidence remains a separate
geometric input.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint MvPolynomial
open HodgeLean.Foundations.Algebraic

namespace HodgeLean.Foundations.Library.Hilbert

local macro "HPoly" n:term:arg I:term:arg P:term:arg : term =>
  `(∃ d₀ : ℕ, ∀ d ≥ d₀, (quotientHilbertFunction $n $I d : ℚ) = Polynomial.eval (d : ℚ) $P)

set_option maxHeartbeats 400000 in
/-- An ideal sheaf gives the degree equations of saturated ideals with a fixed Hilbert polynomial.
Source: `exists_common_hilbert_degree`, `grassmannianRankIdeal_le_pointKer_iff`,
and the rank arguments in `hilbertRankKernel_realized_iff_aux`. -/
theorem exists_fixedPolynomialEquationIdeal
    (minimumDegree : ℕ → Polynomial ℚ → ℕ)
    (hGrowth : ∀ (n D k s : ℕ) (P : Polynomial ℚ),
      (∃ I : SaturatedIdeal n, HPoly n I.ideal P) → minimumDegree n P ≤ D →
      (k : ℚ) = P.eval (D : ℚ) → (s : ℚ) = P.eval ((D + 1 : ℕ) : ℚ) →
      (∀ I : SaturatedIdeal n, HPoly n I.ideal P →
        ∀ d ≥ D, (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) →
      ∀ K : Submodule ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ D),
        Module.finrank ℂ (_ ⧸ K) = k →
        s ≤ Module.finrank ℂ (_ ⧸ nextDegreeProducts n D K) →
        ∃ I : SaturatedIdeal n, HPoly n I.ideal P ∧ equationSpace n I.ideal D = K) :
    ∀ (n : ℕ) (P : Polynomial ℚ), (∃ I : SaturatedIdeal n, HPoly n I.ideal P) →
    ∃ (D k N : ℕ)
      (e : homogeneousSubmodule (Fin (n + 1)) ℂ D ≃ₗ[ℂ] (Fin N → ℂ))
      (J : (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure).left.IdealSheafData),
      (∀ I : SaturatedIdeal n, HPoly n I.ideal P →
        I.ideal = Ideal.span {a | a ∈ I.ideal ∧ ∃ d ≤ D, a.IsHomogeneous d} ∧
        quotientHilbertFunction n I.ideal D = k) ∧
      (∀ g : ComplexPoint (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure), J ≤ g.left.ker ↔
        ∃ I : SaturatedIdeal n, HPoly n I.ideal P ∧
          (f5rep_complexEquiv g : Submodule ℂ (Fin N → ℂ)) =
            (equationSpace n I.ideal D).map e.toLinearMap) :=
  exists_fixedPolynomialEquationIdeal_aux minimumDegree hGrowth

set_option maxHeartbeats 400000 in
example
    (minimumDegree : ℕ → Polynomial ℚ → ℕ)
    (hGrowth : ∀ (n D k s : ℕ) (P : Polynomial ℚ),
      (∃ I : SaturatedIdeal n, HPoly n I.ideal P) → minimumDegree n P ≤ D →
      (k : ℚ) = P.eval (D : ℚ) → (s : ℚ) = P.eval ((D + 1 : ℕ) : ℚ) →
      (∀ I : SaturatedIdeal n, HPoly n I.ideal P →
        ∀ d ≥ D, (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) →
      ∀ K : Submodule ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ D),
        Module.finrank ℂ (_ ⧸ K) = k →
        s ≤ Module.finrank ℂ (_ ⧸ nextDegreeProducts n D K) →
        ∃ I : SaturatedIdeal n, HPoly n I.ideal P ∧ equationSpace n I.ideal D = K)
    (n : ℕ) (P : Polynomial ℚ) (hP : ∃ I : SaturatedIdeal n, HPoly n I.ideal P) :
    ∃ (D k N : ℕ)
      (e : homogeneousSubmodule (Fin (n + 1)) ℂ D ≃ₗ[ℂ] (Fin N → ℂ))
      (J : (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure).left.IdealSheafData),
      (∀ I : SaturatedIdeal n, HPoly n I.ideal P →
        I.ideal = Ideal.span {a | a ∈ I.ideal ∧ ∃ d ≤ D, a.IsHomogeneous d} ∧
        quotientHilbertFunction n I.ideal D = k) ∧
      (∀ g : ComplexPoint (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure), J ≤ g.left.ker ↔
        ∃ I : SaturatedIdeal n, HPoly n I.ideal P ∧
          (f5rep_complexEquiv g : Submodule ℂ (Fin N → ℂ)) =
            (equationSpace n I.ideal D).map e.toLinearMap) ∧
      (∃ g : ComplexPoint (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure),
        J ≤ g.left.ker) := by
  obtain ⟨D, k, N, e, J, hRank, hPoint⟩ :=
    exists_fixedPolynomialEquationIdeal minimumDegree hGrowth n P hP
  obtain ⟨I, hI⟩ := hP
  let G := equationPoint n D k N e I.ideal (hRank I hI).2
  refine ⟨D, k, N, e, J, hRank, hPoint, f5rep_complexEquiv.symm G, ?_⟩
  apply (hPoint _).mpr
  refine ⟨I, hI, ?_⟩
  exact (congrArg (fun K : Module.Grassmannian ℂ (Fin N → ℂ) k =>
    (K : Submodule ℂ (Fin N → ℂ))) (Equiv.apply_symm_apply f5rep_complexEquiv G)).trans
      (equationPoint_submodule n D k N e I.ideal (hRank I hI).2)

end HodgeLean.Foundations.Library.Hilbert
