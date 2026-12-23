module

public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicBasis
public import HodgeLean.Foundations.Program.G34Native.ParabolicGramTransport

@[expose] public section

/-! # From a geometric parabolic similarity to the polarization record -/
set_option maxHeartbeats 400000
noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations HodgeLean.Foundations.Symplectic
open HodgeLean.Foundations.WeilHermitian
namespace HodgeLean.Foundations.Program.G34Native

/-- A geometric linear or antilinear similarity with the actual parabolic cup space supplies
exactly the scale and basis requested by the polarization interface. The similarity
is an explicit input; its construction from the cover is a separate geometric statement.
Source: G34 v1.5, Proposition 7.1 and the definition `g34b_ParabolicPolarization`;
Bourbaki, Algebra, Ch. IX, §1, basis transport. -/
theorem parabolic_polarization_of_similarity {P : wtr_Variety 4}
    (h : wtr_PolarizedWeil 4 P) :
    let hT := torusCohomology_cupProductOf P.X
    letI := hT.finite
    let E := polarizationForm hT h.nondegenerate
    let J := ⟨P.W.J, P.W.J_sq⟩
    let H := weilHermitian E J
      (by simpa [E, polarizationForm] using
        (isRosatiSkew_iff_dualForm h.nondegenerate P.W.J).1 h.rosati)
    (∃ c : ℚ, c ≠ 0 ∧
      ((∃ e : WithJ (HQ P.X 1) J ≃ₗ[ParabolicK] pc_Vpar printedParabolicTuple,
          ∀ x y, H x y = (c : ParabolicK) * printedParabolicHermitian (e x) (e y)) ∨
       (∃ e : WithJ (HQ P.X 1) J ≃ₗ⋆[ParabolicK] pc_Vpar printedParabolicTuple,
          ∀ x y, H x y = (c : ParabolicK) * star (printedParabolicHermitian (e x) (e y))))) →
      g34b_ParabolicPolarization h := by
  intro hT E J H hcomparison
  obtain ⟨c, hc, hlin | hanti⟩ := hcomparison
  · obtain ⟨e, he⟩ := hlin
    refine ⟨c, hc, printedParabolicBasis.map e.symm, Or.inl ?_⟩
    rw [gram_transport_linear H printedParabolicHermitian printedParabolicBasis e
      (c : ParabolicK) he, printedParabolicBasis_gram]
  · obtain ⟨e, he⟩ := hanti
    refine ⟨c, hc, antiTransportBasis printedParabolicBasis e, Or.inr ?_⟩
    rw [gram_transport_antilinear H printedParabolicHermitian printedParabolicBasis e
      (c : ParabolicK) he, printedParabolicBasis_gram]

#print axioms parabolic_polarization_of_similarity
end HodgeLean.Foundations.Program.G34Native
