module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilMarkedIsogeny
public import HodgeLean.Foundations.Program.UniversalFamilyCover

@[expose] public section

/-! Assemble universal-family coverage from polarized period markings. -/

noncomputable section
set_option maxRecDepth 2000
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.HermitianForm
namespace HodgeLean.Foundations.Program

/-- Polarized period markings give the isogeny coverage field of a Weil family.
The output retains the specified fibre function.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §1.2;
van Geemen, LNM 1594, §5.10. -/
theorem weil_family_from_markings {n : ℕ}
    {δ : ℚˣ ⧸ normSubgroup (QuadraticAlgebra ℚ (-3) 0)}
    (u : wtr_Domain n → wtr_Variety n)
    (hm : ∀ τ, wtr_IsMember n δ (u τ))
    (hp : ∀ P, wtr_IsMember n δ P →
      ∃ τ : wtr_Domain n, ∃ e : HQ (u τ).X 1 ≃ₗ[ℚ] HQ P.X 1,
        (∀ x, e ((u τ).W.J x) = P.W.J (e x)) ∧
        (b60c_F (u τ)).map (e.toLinearMap.baseChange ℂ) = b60c_F P ∧
        exteriorPower.map 2 e.toLinearMap
          (polarizationVec (torusCohomology_cupProductOf (u τ).X) (u τ).pol) =
          polarizationVec (torusCohomology_cupProductOf P.X) P.pol) :
    ∃ F : wtr_UniversalFamily n δ, F.univ = u := by
  refine ⟨{ univ := u, member := hm, cover := ?_ }, rfl⟩
  intro P hP
  obtain ⟨τ, e, hJ, hF, hpol⟩ := hp P hP
  obtain ⟨N, hN, f, hf, hi, _, hfJ, hfpol⟩ :=
    weil_marked_isogeny P (u τ) e hJ hF hpol
  refine ⟨τ, f, hf, hi, hfJ, (N : ℚ) ^ 2, ?_, hfpol⟩
  have hNq : (0 : ℚ) < N := Nat.cast_pos.mpr hN
  exact pow_pos hNq 2

#print axioms weil_family_from_markings

end HodgeLean.Foundations.Program
