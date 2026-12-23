module

public import HodgeLean.Foundations.Library.Hilbert.GrassmannianRankLocusDefs
public import HodgeLean.Foundations.Algebraic.GrassmannianRepComplex
import HodgeLean.Foundations.Library.Hilbert.CommonHilbertDegree
import HodgeLean.Foundations.Library.Hilbert.EquationPoints
import HodgeLean.Foundations.Library.Hilbert.GrassmannianRankLocus

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint MvPolynomial
open HodgeLean.Foundations.Algebraic

namespace HodgeLean.Foundations.Library.Hilbert

local macro "HPoly" n:term:arg I:term:arg P:term:arg : term =>
  `(∃ d₀ : ℕ, ∀ d ≥ d₀, (quotientHilbertFunction $n $I d : ℚ) = Polynomial.eval (d : ℚ) $P)

set_option maxHeartbeats 400000 in
theorem exists_fixedPolynomialEquationIdeal_aux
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
            (equationSpace n I.ideal D).map e.toLinearMap) := by
  intro n P hP
  obtain ⟨D, k, s, hD, hk, hs, hcommon⟩ :=
    exists_common_hilbert_degree n P (minimumDegree n P) hP
  let N := Module.finrank ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ D)
  let M := Module.finrank ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ (D + 1))
  let e := degreeCoordinates n D
  let e' := degreeCoordinates n (D + 1)
  haveI : Module.Finite ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ (D + 1)) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (σ := Fin (n + 1)) (R := ℂ) (D + 1))
  have hsM : s ≤ M := by
    obtain ⟨I, hI⟩ := hP
    rw [← (hcommon I hI).2.2.1]
    exact Submodule.finrank_quotient_le (equationSpace n I.ideal (D + 1))
  obtain ⟨hU, J, hJ⟩ := exists_grassmannianRankIdeal n D k N M s e e'
  refine ⟨D, k, N, e, J, fun I hI => ⟨(hcommon I hI).1, (hcommon I hI).2.1⟩, ?_⟩
  intro g
  let G := f5rep_complexEquiv g
  let K := G.toSubmodule.comap e.toLinearMap
  have hmap : K.map e.toLinearMap = G.toSubmodule :=
    Submodule.map_comap_eq_of_surjective e.surjective _
  rw [grassmannianRankIdeal_le_pointKer_iff n D k N M s e e' hsM hU J hJ g]
  change s ≤ Module.finrank ℂ (_ ⧸ nextDegreeProducts n D K) ↔
    ∃ I : SaturatedIdeal n, HPoly n I.ideal P ∧
      G.toSubmodule = (equationSpace n I.ideal D).map e.toLinearMap
  constructor
  · intro hnext
    have hr := G.rankAtStalk_eq (⟨⊥, inferInstance⟩ : PrimeSpectrum ℂ)
    rw [Module.rankAtStalk_eq_finrank_of_free] at hr
    have hK : Module.finrank ℂ (_ ⧸ K) = k :=
      (Submodule.Quotient.equiv K G.toSubmodule e hmap).finrank_eq.trans hr
    obtain ⟨I, hI, heq⟩ :=
      hGrowth n D k s P hP hD hk hs (fun I hI => (hcommon I hI).2.2.2) K hK hnext
    exact ⟨I, hI, heq ▸ hmap.symm⟩
  · rintro ⟨I, hI, heq⟩
    have hK : K = equationSpace n I.ideal D := by
      change G.toSubmodule.comap e.toLinearMap = _
      rw [heq]
      exact Submodule.comap_map_eq_of_injective e.injective _
    rw [hK, ← (hcommon I hI).2.2.1]
    have hle : nextDegreeProducts n D (equationSpace n I.ideal D) ≤
        equationSpace n I.ideal (D + 1) := by
      refine iSup_le fun j => Submodule.map_le_iff_le_comap.mpr ?_
      intro a ha
      exact I.ideal.mul_mem_right (X j) ha
    exact LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective hle)

#print axioms exists_fixedPolynomialEquationIdeal_aux

end HodgeLean.Foundations.Library.Hilbert
