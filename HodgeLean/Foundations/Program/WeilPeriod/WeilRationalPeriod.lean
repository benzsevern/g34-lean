module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilRationalTransport
public import HodgeLean.Foundations.Program.WeilPeriod.WeilChartComplexMarking
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodFibreMarking
public import HodgeLean.Foundations.Program.UniversalFamilyB60cRationalChart

@[expose] public section

noncomputable section
set_option maxRecDepth 8000
open scoped TensorProduct
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
/-- A rational polarized action marking acquires a Hodge-compatible period coordinate.
Source: van Geemen, LNM 1594, §§5.7–5.11; Birkenhake–Lange, §§1.2–1.3, 2.2. -/
theorem weil_period_of_rational_marking (m : ℕ) (q : ℚ) (hq : 0 < q)
    (P : wtr_Variety (m+1)) (hP : wtr_PolarizedWeil (m+1) P)
    (υ : wtr_Domain (m+1)) (e₀ : HQ (weil_period_fibre m q hq υ).X 1 ≃ₗ[ℚ] HQ P.X 1)
    (hJ₀ : ∀ x, e₀ ((weil_period_fibre m q hq υ).W.J x) = P.W.J (e₀ x))
    (hpol₀ : exteriorPower.map 2 e₀.toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (weil_period_fibre m q hq υ).X) (weil_period_fibre m q hq υ).pol) =
      polarizationVec (torusCohomology_cupProductOf P.X) P.pol) :
    ∃ τ : wtr_Domain (m+1), ∃ e : HQ (weil_period_fibre m q hq τ).X 1 ≃ₗ[ℚ] HQ P.X 1,
      (∀ x, e ((weil_period_fibre m q hq τ).W.J x) = P.W.J (e x)) ∧
      (b60c_F (weil_period_fibre m q hq τ)).map (e.toLinearMap.baseChange ℂ) = b60c_F P ∧
      exteriorPower.map 2 e.toLinearMap
        (polarizationVec (torusCohomology_cupProductOf (weil_period_fibre m q hq τ).X) (weil_period_fibre m q hq τ).pol) =
        polarizationVec (torusCohomology_cupProductOf P.X) P.pol := by
  let e₀C := LinearEquiv.baseChange ℚ ℂ _ _ e₀
  let g := (weil_period_homologyEquiv m q hq υ).trans e₀C
  have hJ : ∀ x, g (weil_period_omegaC x) = -(P.W.J.baseChange ℂ) (g x) := by
    intro x
    change e₀C (weil_period_homologyEquiv m q hq υ (weil_period_omegaC x)) = _
    rw [weil_period_marking_action m q hq]
    change e₀C (-((weil_period_fibre m q hq υ).W.J.baseChange ℂ)
      (weil_period_homologyEquiv m q hq υ x)) = _
    rw [map_neg]
    exact congrArg Neg.neg (b60c_complex_action_intertwines (weil_period_fibre m q hq υ) P e₀ hJ₀ _)
  have hE : ∀ x y, (polarizationForm (torusCohomology_cupProductOf P.X)
      hP.nondegenerate).baseChange ℂ (g x) (g y) = (weil_period_E (weil_period_diag m q)).baseChange ℂ x y := by
    intro x y
    exact (weil_complex_polarization_isometry (weil_period_fibre m q hq υ) P (weil_period_polarized m q hq υ) hP
      e₀ hpol₀ _ _).trans (weil_period_marking_form m q hq υ x y)
  have hsigma : ∀ x, g (b2_conj (weil_period_Lattice (Fin (m+1) ⊕ Fin (m+1))) x) = HodgeBlocks.sigmaQ _ (g x) := by
    intro x
    change e₀C (weil_period_homologyEquiv m q hq υ (b2_conj (weil_period_Lattice (Fin (m+1) ⊕ Fin (m+1))) x)) = _
    rw [weil_period_marking_conj m q hq]
    exact (HodgeBlocks.sigmaQ_baseChange e₀.toLinearMap _).symm
  obtain ⟨τ, hτ⟩ := weil_chart_of_complex_marking (weil_period_diag m q) (weil_period_normalization m q)
    (weil_period_normalization_ne m q hq) (weil_period_normalization_sign m q hq) P hP g hJ hE hsigma
  let e := (weil_period_fibreMarking m q hq τ υ).trans e₀
  refine ⟨τ, e, ?_, ?_, ?_⟩
  · intro x
    change e₀ (weil_period_fibreMarking m q hq τ υ ((weil_period_fibre m q hq τ).W.J x)) = _
    rw [weil_period_fibreMarking_action, hJ₀]
    rfl
  · have hcomp : e.toLinearMap.baseChange ℂ ∘ₗ
        (weil_period_homologyEquiv m q hq τ).toLinearMap = g.toLinearMap := by
      apply LinearMap.ext
      intro x
      change (LinearEquiv.baseChange ℚ ℂ _ _
        ((weil_period_fibreMarking m q hq τ υ).trans e₀)) (weil_period_homologyEquiv m q hq τ x) = _
      rw [LinearEquiv.baseChange_trans]
      change e₀C ((LinearEquiv.baseChange ℚ ℂ _ _ (weil_period_fibreMarking m q hq τ υ))
        (weil_period_homologyEquiv m q hq τ x)) = e₀C (weil_period_homologyEquiv m q hq υ x)
      exact congrArg e₀C (weil_period_fibreMarking_comparison m q hq τ υ x)
    have hF : (weil_period_F (weil_period_normalization m q) (wtr_toMat (m+1) τ)).map (weil_period_homologyEquiv m q hq τ).toLinearMap =
        b60c_F (weil_period_fibre m q hq τ) := weil_period_marking_F m q hq τ
    calc
      _ = ((weil_period_F (weil_period_normalization m q) (wtr_toMat (m+1) τ)).map (weil_period_homologyEquiv m q hq τ).toLinearMap).map
          (e.toLinearMap.baseChange ℂ) := congrArg (Submodule.map _) hF.symm
      _ = (weil_period_F (weil_period_normalization m q) (wtr_toMat (m+1) τ)).map (e.toLinearMap.baseChange ℂ ∘ₗ
          (weil_period_homologyEquiv m q hq τ).toLinearMap) :=
        (Submodule.map_comp _ _ _).symm
      _ = b60c_F P := by rw [hcomp]; exact hτ
  · change exteriorPower.map 2 (e₀.toLinearMap ∘ₗ (weil_period_fibreMarking m q hq τ υ).toLinearMap)
      (polarizationVec (torusCohomology_cupProductOf (weil_period_fibre m q hq τ).X)
        (weil_period_fibre m q hq τ).pol) = _
    rw [exteriorPower.map_comp, LinearMap.comp_apply, weil_period_fibreMarking_polarization]
    exact hpol₀

#print axioms weil_period_of_rational_marking

end HodgeLean.Foundations.Program
