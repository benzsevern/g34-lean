module

public import HodgeLean.Foundations.Library.Hilbert.ComplexProjPresentation
public import HodgeLean.Foundations.Library.Hilbert.RegularityGeometry

@[expose] public section

noncomputable section

open AlgebraicGeometry ProjSpaceCech

namespace HodgeLean.Foundations.Library.Hilbert.ComplexFieldRegularityProofs

theorem complexProj_uniform_native_regularity_aux (n : ℕ) (P : Polynomial ℚ) :
    ∃ m : ℕ, ∀ (J : (degreeProjectiveSpace n).left.IdealSheafData),
      (∃ b : ℕ, ∀ d ≥ b, (complexProjQuotientRank J d : ℚ) = P.eval (d : ℚ)) →
      ∃ I : SaturatedIdeal n, ComplexProjPresents I J ∧
        ∀ i : ℕ, 0 < i → Subsingleton
          (GradedModule.H ((idealCechModule n I.ideal).shift ((m : ℤ) - i)) i) := by
  obtain ⟨m, hm⟩ := uniform_native_regularity_aux n P
  refine ⟨m, fun J hP => ?_⟩
  obtain ⟨I, hIJ⟩ := complexProj_exists_saturatedIdeal J
  obtain ⟨a, ha⟩ := complexProj_eventual_sectionRank hIJ
  obtain ⟨b, hb⟩ := hP
  have hpoly : ∃ c : ℕ, ∀ d ≥ c,
      (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ) := by
    refine ⟨max a b, fun d hd => ?_⟩
    rw [ha d ((le_max_left a b).trans hd), hb d ((le_max_right a b).trans hd)]
  exact ⟨I, hIJ, hm I.ideal I.homogeneous I.saturated hpoly⟩

#print axioms complexProj_uniform_native_regularity_aux

end HodgeLean.Foundations.Library.Hilbert.ComplexFieldRegularityProofs
