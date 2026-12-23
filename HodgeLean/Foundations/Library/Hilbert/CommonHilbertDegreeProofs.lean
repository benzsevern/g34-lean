module

public import HodgeLean.Foundations.Library.Hilbert.BoundedIdeals

@[expose] public section

/-! # Proofs for the common Hilbert degree -/

open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

/-- Raise the common generation and postulation threshold and read off two ranks.
Source: uniform_generation_aux, via uniform_native_regularity_aux,
native_regularity_generates_aux and native_regularity_postulation_aux. -/
theorem exists_common_hilbert_degree_aux (n : ℕ) (P : Polynomial ℚ) (m : ℕ)
    (hP : ∃ I : SaturatedIdeal n, ∃ d₀ : ℕ, ∀ d ≥ d₀,
      (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) :
    ∃ D r s : ℕ, m ≤ D ∧
      (r : ℚ) = P.eval (D : ℚ) ∧
      (s : ℚ) = P.eval ((D + 1 : ℕ) : ℚ) ∧
      ∀ I : SaturatedIdeal n,
        (∃ d₀ : ℕ, ∀ d ≥ d₀,
          (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) →
        I.ideal = Ideal.span {a | a ∈ I.ideal ∧ ∃ d ≤ D, a.IsHomogeneous d} ∧
        quotientHilbertFunction n I.ideal D = r ∧
        quotientHilbertFunction n I.ideal (D + 1) = s ∧
        ∀ d ≥ D, (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ) := by
  obtain ⟨bound, huniform⟩ := uniform_generation_aux n P
  obtain ⟨I₀, hI₀⟩ := hP
  let D := max m bound
  have hbound : bound ≤ D := le_max_right m bound
  have hnext : bound ≤ D + 1 := hbound.trans (Nat.le_succ D)
  obtain ⟨_, hpost₀⟩ := huniform I₀ hI₀
  refine ⟨D, quotientHilbertFunction n I₀.ideal D,
    quotientHilbertFunction n I₀.ideal (D + 1), le_max_left m bound,
    hpost₀ D hbound, hpost₀ (D + 1) hnext, ?_⟩
  intro I hI
  obtain ⟨hgen, hpost⟩ := huniform I hI
  refine ⟨?_, ?_, ?_, fun d hd => hpost d (hbound.trans hd)⟩
  · apply le_antisymm
    · calc
        I.ideal = _ := hgen
        _ ≤ _ := Ideal.span_mono (by
          rintro a ⟨ha, d, hd, hhom⟩
          exact ⟨ha, d, hd.trans hbound, hhom⟩)
    · exact Ideal.span_le.mpr fun _ ha => ha.1
  · exact_mod_cast (hpost D hbound).trans (hpost₀ D hbound).symm
  · exact_mod_cast (hpost (D + 1) hnext).trans (hpost₀ (D + 1) hnext).symm

#print axioms exists_common_hilbert_degree_aux

end HodgeLean.Foundations.Library.Hilbert
